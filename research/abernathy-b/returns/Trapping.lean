import Segment
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A finite return includes an actual solution segment. Quantification
    over complete orbits alone would leave existence open. -/
def Leg (b : ℝ) (p q : Section) : Prop :=
  ∃ T ∈ Icc (1:ℝ) 40, ∃ y, Walk b y T ∧ y 0 = embedPeak b p ∧ y T = embedPeak b q

theorem Leg.next {b : ℝ} {p q : Section} (flight : Leg b p q)
    {x : ℝ → Pt} (a : Ahead b x) (start : x 0 = embedPeak b p) :
    ∃ T ∈ Icc (1:ℝ) 40, x T = embedPeak b q := by
  obtain ⟨T,ht,y,d,u,v⟩ := flight
  have eq := (a.walk T).unique d (start.trans u.symm)
  exact ⟨T,ht,(eq (right_mem_Icc.mpr (zero_le_one.trans ht.1))).trans v⟩

theorem Leg.returns {b : ℝ} {p q : Section} (flight : Leg b p q) :
    returns b p q := by
  intro z dz init
  obtain ⟨T,ht,hT⟩ := flight.next dz.ahead init
  exact ⟨T,zero_lt_one.trans_le ht.1,hT⟩

/-- Continuity of the displacement and its strict decrease away from a
    fixed point give arbitrarily small invariant section neighbourhoods. -/
theorem sublevel_trap {B : Set Section} {P : Section → Section}
    {d : Section → Section → ℝ} (compact : IsCompact B) (inv : MapsTo P B B)
    (cont : ContinuousOn (fun x => d x (P x)) B)
    (shrink : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d (P x) (P y) < d x y)
    {p : Section} (inter : B ∈ 𝓝 p) (fixed : P p = p)
    {V : Set Section} (near : V ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ B ∧ U ⊆ V ∧ MapsTo P U U := by
  let f := fun x => d x (P x)
  have hp := mem_of_mem_nhds inter
  have desc (x : Section) (hx : x ∈ B) (hne : x ≠ p) : f (P x) < f x := by
    apply shrink x hx _ (inv hx)
    intro eq
    have e := shrink x hx p hp hne
    rw [← eq,fixed] at e
    exact lt_irrefl _ e
  have least (x : Section) (hx : x ∈ B) (hne : x ≠ p) : f p < f x := by
    obtain ⟨q,hq,minimal⟩ := compact.exists_isMinOn ⟨p,hp⟩ cont
    have eq : q = p := by
      by_contra nq
      exact (desc q hq nq).not_ge (minimal (inv hq))
    subst q
    exact lt_of_le_of_lt (minimal (inv hx)) (desc x hx hne)
  obtain ⟨O,sub,op,po⟩ := mem_nhds_iff.mp near
  by_cases ne : (B \ O).Nonempty
  · obtain ⟨q,hq,minimal⟩ := (compact.diff op).exists_isMinOn ne
      (cont.mono sdiff_subset)
    have e := least q hq.1 (by rintro rfl; exact hq.2 po)
    have cf : ContinuousAt f p := (cont p hp).continuousAt inter
    refine ⟨B ∩ f ⁻¹' Iio (f q), inter_mem inter (cf.preimage_mem_nhds (Iio_mem_nhds e)),
      inter_subset_left,?_,?_⟩
    · intro x hx
      apply sub
      by_contra no
      exact (show f x < f q from hx.2).not_ge (minimal ⟨hx.1,no⟩)
    · intro x hx
      refine ⟨inv hx.1,?_⟩
      change f (P x) < f q
      by_cases eq : x = p
      · rw [eq,fixed]; exact e
      · exact (desc x hx.1 eq).trans hx.2
  · exact ⟨B,inter,Subset.rfl,fun x hx =>
      sub (by by_contra no; exact ne ⟨x,hx,no⟩),inv⟩

/-- The selected return times may be discontinuous here. Lower and upper
    bounds suffice to concatenate the estimates for every real time. -/
theorem track_legs {b ε : ℝ} {U : Set Section} {P : Section → Section}
    {g : ℝ → Pt} (inv : MapsTo P U U)
    (next : ∀ p ∈ U, Leg b p (P p))
    (near : ∀ x, Walk b x 40 → ∀ p ∈ U, x 0 = embedPeak b p →
      ∀ t ∈ Icc (0:ℝ) 40, dist (x t) (g t) < ε)
    (n : ℕ) {x : ℝ → Pt} (a : Ahead b x) {p : Section} (hp : p ∈ U)
    (start : x 0 = embedPeak b p) {t : ℝ} (ht : t ∈ Icc (0:ℝ) n) :
    ∃ s : ℝ, dist (x t) (g s) < ε := by
  induction n generalizing x p t with
  | zero =>
    exact ⟨t,near x (a.walk _) p hp start t ⟨ht.1,by simpa using
      (ht.2.trans (by norm_num : ((0:ℕ):ℝ) ≤ 40))⟩⟩
  | succ n ih =>
    by_cases small : t ≤ 40
    · exact ⟨t,near x (a.walk _) p hp start t ⟨ht.1,small⟩⟩
    obtain ⟨τ,hτ,hit⟩ := (next p hp).next a start
    have start' : x (τ+0) = embedPeak b (P p) := by simpa using hit
    have short : t-τ ∈ Icc (0:ℝ) n := by
      have h := ht.2
      rw [Nat.cast_succ] at h
      constructor <;> linarith [hτ.1,hτ.2]
    simpa only [add_sub_cancel] using
      ih (a.shift (zero_le_one.trans hτ.1)) (inv hp) start' short
end
end AGlob.Entry
#print axioms AGlob.Entry.sublevel_trap
#print axioms AGlob.Entry.track_legs
