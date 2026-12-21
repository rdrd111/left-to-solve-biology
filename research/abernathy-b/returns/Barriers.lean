import Panels
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A moving domain specified by a finite family of strict inequalities. -/
structure Barrier where
  n : ℕ
  f : Fin n → ℝ × Pt → ℝ
  D : Fin n → ℝ × Pt → (ℝ × Pt →L[ℝ] ℝ)

def Barrier.region (A : Barrier) (t : ℝ) : Set Pt := {x | ∀ i, A.f i (t,x) < 0}

structure Inward (b T : ℝ) (A : Barrier) : Prop where
  diff : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (A.f i) (A.D i (t,x)) (t,x)
  boundary : ∀ i, ∀ t ∈ Ioc 0 T, ∀ x, (∀ j, A.f j (t,x) ≤ 0) →
    A.f i (t,x) = 0 → A.D i (t,x) (1,rhs b x) < 0

variable {b T : ℝ} {y : ℝ → Pt} {A : Barrier}

/-- A first contact would have nonnegative left derivative. -/
theorem Inward.stay (h : Inward b T A) (dy : orbit b y) (start : y 0 ∈ A.region 0) :
    ∀ t ∈ Icc 0 T, y t ∈ A.region t := by
  let f := fun i t => A.f i (t,y t)
  have d (i : Fin A.n) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (f i) (A.D i (t,y t) (1,rhs b (y t))) t :=
    (h.diff i t ht (y t)).comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (dy t))
  have c (i : Fin A.n) : ContinuousOn (f i) (Icc 0 T) :=
    fun t ht => (d i t ht).continuousAt.continuousWithinAt
  let bad := {s : ℝ | ∃ i, 0 ≤ f i s}
  have closed : IsClosed (Icc 0 T ∩ bad) := by
    unfold bad
    rw [Set.ofPred_exists,inter_iUnion]
    exact isClosed_iUnion_of_finite fun i => isClosed_Icc.isClosed_le continuousOn_const (c i)
  intro t ht k
  by_contra! no
  obtain ⟨u,⟨hu,i,ge⟩,first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ m => m.1)).exists_isLeast
    (show (Icc 0 T ∩ bad).Nonempty from ⟨t,ht,k,no⟩)
  have pos : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact (start i).not_ge ge)
  have before (j : Fin A.n) (s : ℝ) (hs : s ∈ Ico 0 u) : f j s < 0 :=
    lt_of_not_ge fun hbad => hs.2.not_ge (first ⟨⟨hs.1,hs.2.le.trans hu.2⟩,j,hbad⟩)
  have edge (j : Fin A.n) : f j u ≤ 0 := by
    apply le_of_tendsto ((d j u hu).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio u)))
    filter_upwards [Ioo_mem_nhdsLT pos] with s m
    exact (before j s ⟨m.1.le,m.2⟩).le
  have rise := left_sign pos (f:=f i) (fun s hs => by
    rcases hs.2.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (before i s ⟨hs.1,lt⟩).le.trans ge) (d i u hu)
  exact (h.boundary i u ⟨pos,hu.2⟩ (y u) edge (le_antisymm (edge i) ge)).not_ge rise

/-- Concatenated barrier certificates. Their hypotheses do not quantify
    over solutions of the differential equation. -/
inductive Route (b : ℝ) : ℝ → Set Pt → Set Pt → Prop
  | start {K L : Set Pt} (inc : K ⊆ L) : Route b 0 K L
  | add {t h : ℝ} {K L M : Set Pt} {B : Barrier}
      (prev : Route b t K L) (pos : 0 ≤ h) (step : Inward b h B)
      (enter : L ⊆ B.region 0) (leave : B.region h ⊆ M) : Route b (t+h) K M

theorem orbit.move (dy : orbit b y) (v : ℝ) : orbit b (fun t => y (t+v)) :=
  fun t => (dy (t+v)).comp_add_const t v

theorem Route.sound {K L : Set Pt} (r : Route b T K L) (dy : orbit b y)
    (start : y 0 ∈ K) : 0 ≤ T ∧ y T ∈ L := by
  induction r with
  | start sub => exact ⟨le_rfl,sub start⟩
  | @add t h K L M B prev pos step enter leave ih =>
    obtain ⟨t0,atT⟩ := ih start
    have e := step.stay (dy.move t) (by simp only [zero_add]; exact enter atT) h (right_mem_Icc.mpr pos)
    rw [add_comm]
    exact ⟨add_nonneg pos t0,leave e⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.Inward.stay
#print axioms AGlob.Entry.Route.sound
