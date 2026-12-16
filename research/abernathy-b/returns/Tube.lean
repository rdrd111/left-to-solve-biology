import Arc
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The derivative bound need only hold while the error is inside the tube. -/
theorem tube {e de : ℝ → Pt} {h R C : ℝ}
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt e (de t) t)
    (bound : ∀ t ∈ Icc 0 h, ‖e t‖ < R → ‖de t‖ ≤ C)
    (hc : 0 ≤ C)
    (start : ‖e 0‖ + C*h < R)
    (t : ℝ) (ht : t ∈ Icc 0 h) :
    ‖e t‖ ≤ ‖e 0‖ + C*t := by
  have step (s : ℝ) (hs : s ∈ Icc 0 h) (inside : ∀ u ∈ Ico 0 s, ‖e u‖ < R) :
      ‖e s‖ ≤ ‖e 0‖ + C*s := by
    have d := norm_image_sub_le_of_norm_deriv_le_segment' (f:=e) (f':=de)
      (a:=0) (b:=s) (C:=C)
      (fun u hu => (hd u ⟨hu.1,hu.2.trans hs.2⟩).hasDerivWithinAt)
      (fun u hu => bound u ⟨hu.1,hu.2.le.trans hs.2⟩ (inside u hu))
      s (right_mem_Icc.mpr hs.1)
    rw [sub_zero] at d
    exact (norm_le_norm_sub_add (e s) (e 0)).trans (by linarith)
  have cont : ContinuousOn (fun s => ‖e s‖) (Icc 0 h) :=
    fun s hs => (hd s hs).continuousAt.norm.continuousWithinAt
  have closed : IsClosed (Icc 0 h ∩ (fun s => ‖e s‖) ⁻¹' Ici R) :=
    cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  apply step t ht
  intro u hu
  by_contra! hbad
  obtain ⟨s,⟨hs,he⟩,least⟩ := (isCompact_Icc.inter_right closed).exists_isLeast
    (show (Icc 0 h ∩ _).Nonempty from ⟨u,⟨hu.1,hu.2.le.trans ht.2⟩,⟨⟨hu.1,hu.2.le.trans ht.2⟩,hbad⟩⟩)
  have k := step s hs (by
    intro v hv
    have vs : v ∈ Icc 0 h := ⟨hv.1,hv.2.le.trans hs.2⟩
    exact lt_of_not_ge (fun bad => hv.2.not_ge (least ⟨vs,vs,bad⟩)))
  exact (show R ≤ ‖e s‖ from he.2).not_gt
    (k.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hc) _).trans_lt start))

/-- A verified transport relation for a fixed time, composable across steps. -/
def Carries (F : Pt → Pt) (h : ℝ) (A B : Set Pt) : Prop :=
  0 ≤ h ∧ ∀ y : ℝ → Pt, (∀ t, 0 < t → HasDerivAt y (F (y t)) t) →
    ∀ v, 0 < v → y v ∈ A → y (v+h) ∈ B

theorem Carries.chain {F : Pt → Pt} {h k : ℝ} {A B D : Set Pt}
    (a : Carries F h A B) (b : Carries F k B D) : Carries F (h+k) A D := by
  refine ⟨add_nonneg a.1 b.1,?_⟩
  intro y dy v hv mem
  rw [← add_assoc]
  exact b.2 y dy _ (add_pos_of_pos_of_nonneg hv a.1) (a.2 y dy v hv mem)

/-- A posteriori certificate for an approximate path with bounded residual.
    The local Lipschitz estimate is required only relative to the path. -/
theorem residual_step {F : Pt → Pt} {p dp : ℝ → Pt} {h R L D ε : ℝ}
    (hh : 0 ≤ h) (hl : 0 ≤ L) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (path : ∀ t ∈ Icc 0 h, HasDerivAt p (dp t) t)
    (res : ∀ t ∈ Icc 0 h, ‖F (p t) - dp t‖ ≤ D)
    (lip : ∀ t ∈ Icc 0 h, ∀ z, ‖z-p t‖ < R → ‖F z-F (p t)‖ ≤ L*‖z-p t‖)
    (budget : ε + (L*R+D)*h ≤ R) :
    Carries F h (Metric.ball (p 0) ε) (Metric.ball (p h) (ε+(L*R+D)*h)) := by
  refine ⟨hh,?_⟩
  intro y dy v hv mem
  rw [Metric.mem_ball,dist_eq_norm] at mem ⊢
  let e := fun t => y (t+v)-p t
  let de := fun t => F (y (t+v))-dp t
  have der (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt e (de t) t :=
    ((dy _ (add_pos_of_nonneg_of_pos ht.1 hv)).comp_add_const t v).sub (path t ht)
  have bd (t : ℝ) (ht : t ∈ Icc 0 h) (ht' : ‖e t‖ < R) : ‖de t‖ ≤ L*R+D := by
    have d := (lip t ht (y (t+v)) ht').trans (mul_le_mul_of_nonneg_left ht'.le hl)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (p t)) _).trans (add_le_add d (res t ht))
  have start : ‖e 0‖ < ε := by simpa [e] using mem
  have k := tube der bd (add_nonneg (mul_nonneg hl hr) hd)
    (lt_of_lt_of_le (add_lt_add_left start _) budget) h (right_mem_Icc.mpr hh)
  rw [add_comm v h]
  exact k.trans_lt (add_lt_add_left start _)

/-- The endpoint is visited arbitrarily late, even when the input is
    merely a cluster point and never attained. -/
theorem Carries.visits {F : Pt → Pt} {h : ℝ} {A B : Set Pt} {y : ℝ → Pt}
    (c : Carries F h A B) (dy : ∀ t, 0 < t → HasDerivAt y (F (y t)) t)
    (freq : ∃ᶠ v in atTop, y v ∈ A) : ∃ᶠ v in atTop, y v ∈ B := by
  apply frequently_atTop.mpr
  intro T
  obtain ⟨v,hv,mem⟩ := frequently_atTop.mp freq (max T 1)
  exact ⟨v+h,(le_max_left _ _).trans (hv.trans (le_add_of_nonneg_right c.1)),
    c.2 y dy v (lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hv)) mem⟩

/-- Different surviving tiles and parameter values can use different
    step counts, durations and open entrance neighbourhoods. -/
def Transported (b : ℝ) (target : Mode → ℝ → Set Pt) : Prop :=
  ∀ m a, Kept m a → ∀ r s t, a.contains b r s t → (m = .low → 0 < amp b r) →
    ∃ h A, A ∈ 𝓝 (input m b r s t) ∧ Carries (field m b r) h A (target m r)

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem transport_reduction {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    {target : Mode → ℝ → Set Pt} (transport : Transported b target)
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧ (m = .low → 0 < amp b r) ∧
      ∃ᶠ v in atTop, chart m b r (normX b (x v)) ∈ target m r := by
  obtain ⟨m,a,k,r,s,t,mem,pa,dy,vis⟩ := arc_entry hb hu hs h0 nt
  obtain ⟨_,A,ha,c⟩ := transport m a k r s t mem pa
  exact ⟨m,a,k,r,s,t,mem,pa,c.visits dy (vis A ha)⟩

end
end AGlob.Entry
#print axioms AGlob.Entry.tube
#print axioms AGlob.Entry.residual_step
#print axioms AGlob.Entry.Carries.chain
#print axioms AGlob.Entry.Carries.visits
#print axioms AGlob.Entry.transport_reduction
