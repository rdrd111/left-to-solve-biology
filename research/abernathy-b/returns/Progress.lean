import Peak
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A return relation need not be single valued outside the central band.
    A nonempty set of admissible amplitudes closed under at least one
    progress choice per point must intersect the band. -/
theorem enter_band {S : Set ℝ} {lo hi η : ℝ} (pos : ∀ a ∈ S, 0 < a)
    (ne : S.Nonempty) (hl : 0 < lo) (margin : 0 < η) (small : η < 1)
    (up : ∀ a ∈ S, a < lo → ∃ A ∈ S, (1+η)*a ≤ A ∧ A ≤ hi)
    (down : ∀ a ∈ S, hi < a → ∃ A ∈ S, A ≤ (1-η)*a ∧ lo ≤ A) :
    ∃ a ∈ S, a ∈ Icc lo hi := by
  by_contra miss
  have above (x : ℝ) (hx : x ∈ S) : lo ≤ x := by
    by_contra! low
    let P := S ∩ Iio lo
    have mem : x ∈ P := ⟨hx,low⟩
    have bd : BddAbove P := ⟨lo,fun _ h => le_of_lt h.2⟩
    have pp := (pos x hx).trans_le (le_csSup bd mem)
    have den : 0 < 1+η := by linarith
    have q : sSup P ≤ sSup P/(1+η) := by
      apply csSup_le ⟨x,mem⟩
      intro a ha
      obtain ⟨A,hA,hg,hu⟩ := up a ha.1 ha.2
      have l : A < lo := lt_of_not_ge (fun h => miss ⟨A,hA,h,hu⟩)
      rw [le_div_iff₀ den,mul_comm]
      exact hg.trans (le_csSup bd ⟨hA,l⟩)
    rw [le_div_iff₀ den] at q
    linarith only [q,mul_pos pp margin]
  have bd : BddBelow S := ⟨lo,above⟩
  have pd := hl.trans_le (le_csInf ne above)
  have den := sub_pos.mpr small
  have q : sInf S/(1-η) ≤ sInf S := by
    apply le_csInf ne
    intro a ha
    have h : hi < a := lt_of_not_ge (fun k => miss ⟨a,ha,above a ha,k⟩)
    obtain ⟨A,hA,step,_⟩ := down a ha h
    rw [div_le_iff₀ den,mul_comm]
    exact (csInf_le bd hA).trans step
  rw [div_le_iff₀ den] at q
  linarith only [q,mul_pos pd margin]

abbrev Section := ℝ × ℝ × ℝ

/-- On a compact invariant subset, minimize displacement in the selected
    weighted distance. Strict decrease alone suffices here. -/
theorem compact_fixed {B K : Set Section} {P : Section → Section}
    {d : Section → Section → ℝ} (sub : K ⊆ B)
    (compact : IsCompact K) (ne : K.Nonempty) (inv : MapsTo P K K)
    (cont : ContinuousOn (fun x => d x (P x)) B)
    (shrink : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d (P x) (P y) < d x y) :
    ∃ x ∈ K, P x = x ∧ ∀ y ∈ B, P y = y → y = x := by
  obtain ⟨x,hx,minimal⟩ := compact.exists_isMinOn ne (cont.mono sub)
  have e : P x = x := by
    by_contra h
    exact (shrink x (sub hx) (P x) (sub (inv hx)) (Ne.symm h)).not_ge
      (minimal (inv hx))
  refine ⟨x,hx,e,?_⟩
  intro y hy eq
  by_contra h
  have k := shrink y hy x (sub hx) h
  rw [e,eq] at k
  exact lt_irrefl _ k

structure Window where
  lo : ℝ
  hi : ℝ
  ds : ℝ
  dt : ℝ

def Window.core (w : Window) : Set Section :=
  Icc w.lo w.hi ×ˢ (Icc (-w.ds) w.ds ×ˢ Icc (-w.dt) w.dt)
def Window.outer (w : Window) : Set Section :=
  Ioc (0:ℝ) 7.25 ×ˢ (Icc (-w.ds) w.ds ×ˢ Icc (-w.dt) w.dt)

def profileS (b A : ℝ) :=
  let x := (100*b-88)/12
  let y := 2*A/(A+2)
  (52501590 + x*(-6169842+x*130873) +
    y*(9369718 + x*(5341731+x*707284) +
    y*(585474 + x*(-1674239-x*1518183) +
    y*(1424701 + x*(-770773+x*1298672)))))/100000000

def profileJ (b A : ℝ) :=
  let x := (100*b-88)/12
  let y := 2*A/(A+2)
  (3001448 + x*(292770-x*45058) +
    y*(-338050 + x*(-290407+x*976) +
    y*(-125335 + x*(79261+x*128666) +
    y*(-75482 + x*(56548-x*122642)))))/100000000

def embedPeak (b : ℝ) (p : Section) : Pt :=
  peakState b p.1 (p.2.1+profileS b p.1) (p.2.2+profileJ b p.1)

def intermediate (b : ℝ) (p : Section) : Prop :=
  (p.1 ∈ Ioc (0:ℝ) 2.2 ∧ 0.87899 ≤ b ∧ |p.2.1| ≤ 0.020 ∧ |p.2.2| ≤ 0.007) ∨
  (p.1 ∈ Icc (2.2:ℝ) 3.4 ∧ 0.904 ≤ b ∧ |p.2.1| ≤ 0.018 ∧ |p.2.2| ≤ 0.005) ∨
  (p.1 ∈ Icc (3.4:ℝ) 4.6 ∧ 0.946 ≤ b ∧ |p.2.1| ≤ 0.012 ∧ |p.2.2| ≤ 0.003) ∨
  (p.1 ∈ Icc (4.6:ℝ) 5.75 ∧ 0.980 ≤ b ∧ |p.2.1| ≤ 0.007 ∧ |p.2.2| ≤ 0.0015) ∨
  (p.1 ∈ Icc (5.75:ℝ) 7.25 ∧ 0.995 ≤ b ∧ |p.2.1| ≤ 0.0025 ∧ |p.2.2| ≤ 0.0008)

def orbit (b : ℝ) (z : ℝ → Pt) := ∀ t, HasDerivAt z (rhs b (z t)) t

def returns (b : ℝ) (p q : Section) : Prop :=
  ∀ z, orbit b z → z 0 = embedPeak b p → ∃ t : ℝ, 0 < t ∧ z t = embedPeak b q

theorem state_orbit {b : ℝ} {y : ℝ → Pt} (w : Wide b y) {x : Pt}
    (hx : x ∈ state b '' omega4 y) :
    ∃ z, orbit b z ∧ z 0 = x ∧ ∀ t, z t ∈ state b '' omega4 y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨f,init,h⟩ := whole w hu
  refine ⟨fun t => state b (f t),?_,by simp [init],fun t => ⟨_,(h t).1,rfl⟩⟩
  intro t
  exact chart_deriv_at (m:=.up) (r:=0) w.hp (by simp) (h t).2

theorem returns.stays {b : ℝ} {y : ℝ → Pt} (w : Wide b y) {p q : Section}
    (h : returns b p q) (hp : embedPeak b p ∈ state b '' omega4 y) :
    embedPeak b q ∈ state b '' omega4 y := by
  obtain ⟨z,dz,init,mem⟩ := state_orbit w hp
  obtain ⟨t,_,e⟩ := h z dz init
  rw [← e]
  exact mem t

/-- Hypotheses still to be certified on the individual return boxes.
    The progress factor is the exact decimal margin from group 1. -/
structure ReturnTests (b : ℝ) (W : Window) (P : Section → Section)
    (d : Section → Section → ℝ) : Prop where
  positive : 0 < W.lo
  peak_cont : ContinuousOn (embedPeak b) W.core
  invariant : MapsTo P W.core W.core
  cycle : ∀ p ∈ W.core, returns b p (P p)
  gap : ContinuousOn (fun p => d p (P p)) W.core
  shrink : ∀ p ∈ W.core, ∀ q ∈ W.core, p ≠ q → d (P p) (P q) < d p q
  below : ∀ p ∈ W.outer, p.1 < W.lo →
    ∃ q ∈ W.outer, returns b p q ∧ (1+0.00000005)*p.1 ≤ q.1 ∧ q.1 ≤ W.hi
  above : ∀ p ∈ W.outer, W.hi < p.1 →
    ∃ q ∈ W.outer, returns b p q ∧ q.1 ≤ (1-0.00000005)*p.1 ∧ W.lo ≤ q.1
  middle : ∀ p, intermediate b p → p ∈ W.outer ∨ ∃ q ∈ W.outer, returns b p q

theorem ReturnTests.fixed_in_limit {b : ℝ} {y : ℝ → Pt} (w : Wide b y)
    {W : Window} {P : Section → Section} {d : Section → Section → ℝ}
    (a : ReturnTests b W P d) {p : Section} (ep : intermediate b p)
    (hp : embedPeak b p ∈ state b '' omega4 y) :
    ∃ u ∈ W.core, embedPeak b u ∈ state b '' omega4 y ∧ P u = u ∧
      ∀ v ∈ W.core, P v = v → v = u := by
  let K := state b '' omega4 y
  let S := {r : ℝ | ∃ x ∈ W.outer, embedPeak b x ∈ K ∧ x.1 = r}
  have ne : S.Nonempty := by
    rcases a.middle p ep with ok|⟨q,hq,ret⟩
    · exact ⟨_,p,ok,hp,rfl⟩
    · exact ⟨_,q,hq,ret.stays w hp,rfl⟩
  have meet : ∃ r ∈ S, r ∈ Icc W.lo W.hi := by
    apply enter_band (η:=0.00000005) _ ne a.positive (by norm_num) (by norm_num)
    · rintro _ ⟨x,hx,mx,rfl⟩ h
      obtain ⟨q,hq,ret,s,t⟩ := a.below x hx h
      exact ⟨_,⟨q,hq,ret.stays w mx,rfl⟩,s,t⟩
    · rintro _ ⟨x,hx,mx,rfl⟩ h
      obtain ⟨q,hq,ret,s,t⟩ := a.above x hx h
      exact ⟨_,⟨q,hq,ret.stays w mx,rfl⟩,s,t⟩
    · rintro _ ⟨x,hx,_,rfl⟩
      exact hx.1.1
  obtain ⟨_,⟨x,hx,mx,rfl⟩,bx⟩ := meet
  have kc : IsCompact K := w.omega_compact.image (chart_cont .up b 0)
  have bc : IsCompact W.core := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have cl := a.peak_cont.preimage_isClosed_of_isClosed bc.isClosed kc.isClosed
  have compact := bc.of_isClosed_subset cl inter_subset_left
  obtain ⟨u,⟨hu,ku⟩,eq,unique⟩ := compact_fixed (P:=P) inter_subset_left compact
    ⟨x,⟨bx,hx.2⟩,mx⟩ (fun {v} hv => ⟨a.invariant hv.1,(a.cycle v hv.1).stays w hv.2⟩)
    a.gap a.shrink
  exact ⟨u,hu,ku,eq,unique⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.ReturnTests.fixed_in_limit
