import Cycle
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- Stability is required only near one phase of the candidate cycle,
    and only for forward solutions. -/
def StableAt (N : ℝ) (g : ℝ → State) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x, IsSolution N x → dist (x 0) (g 0) < δ →
      ∀ t : ℝ, 0 ≤ t → ∃ s ∈ Icc (0:ℝ) T, dist (x t) (g s) < ε

def Approaches (x g : ℝ → State) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ s ∈ Icc (0:ℝ) T, dist (x t) (g s) < ε

theorem positive_shift {N v : ℝ} {x : ℝ → State} (h : IsSolution N x)
    (hv : 0 < v) : IsSolution N (fun t => x (v+t)) := by
  refine ⟨fun t ht => h.1 _ (add_nonneg hv.le ht),?_⟩
  intro t ht
  have p := add_pos_of_pos_of_nonneg hv ht
  exact (((h.2 _ p.le).hasDerivAt (Ici_mem_nhds p)).comp_const_add v t).hasDerivWithinAt

theorem attraction_of_anchor {N T : ℝ} {x g : ℝ → State}
    (h : IsSolution N x) (stable : StableAt N g T) (anchor : g 0 ∈ omega4 x) :
    Approaches x g T := by
  intro ε hp
  obtain ⟨δ,hd,keep⟩ := stable ε hp
  change MapClusterPt (g 0) atTop x at anchor
  have freq := mapClusterPt_iff_frequently.mp anchor _ (Metric.ball_mem_nhds _ hd)
  obtain ⟨v,near,p⟩ := (freq.and_eventually (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_ge_atTop v] with t ht
  simpa only [add_sub_cancel] using
    keep _ (positive_shift h p) (by simpa using Metric.mem_ball.mp near) (t-v) (sub_nonneg.mpr ht)

theorem omega_subset_of_approaches {T : ℝ} {x g : ℝ → State}
    (cg : Continuous g) (near : Approaches x g T) :
    omega4 x ⊆ g '' Icc 0 T := by
  intro u hu
  rw [← (isCompact_Icc.image cg).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hp
  change MapClusterPt u atTop x at hu
  have freq := mapClusterPt_iff_frequently.mp hu _ (Metric.ball_mem_nhds u (half_pos hp))
  obtain ⟨v,hv,s,hs,k⟩ := (freq.and_eventually (near _ (half_pos hp))).exists
  have d := Metric.mem_ball.mp hv
  refine ⟨g s,⟨s,hs,rfl⟩,(dist_triangle u (x v) (g s)).trans_lt ?_⟩
  rw [dist_comm u]
  linarith

theorem original_to_state {b : ℝ} {g : ℝ → State} (bp : 0 < b) (hu : b < 1)
    (dg : ∀ t, HasDerivAt g
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g t)) t) :
    orbit b (fun t => state b (normX b (g t))) := by
  intro t
  have dn : HasDerivAt (fun v => normX b (g v)) (flow b (normX b (g t))) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply (((hasDerivAt_pi.mp (dg t) i).sub_const (offsetX b i)).div_const
      (scaleX b i)).congr_deriv
    have e := scale_field bp (normX b (g t)) i
    rw [physical_norm bp hu.le] at e
    rw [e,mul_div_cancel_left₀ _ (scale_pos bp hu.le i).ne']
  exact chart_deriv_at (m:=.up) (r:=0) bp (by simp) dn

theorem common_cycle {b : ℝ} {f g : ℝ → State} {K J : Set State}
    (bp : 0 < b) (hu : b < 1) (hk : IsCompact K) (hj : IsCompact J)
    (df : ∀ t, f t ∈ K ∧ HasDerivAt f
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (f t)) t)
    (dg : ∀ t, g t ∈ J ∧ HasDerivAt g
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g t)) t)
    (same : state b (normX b (f 0)) = state b (normX b (g 0))) : f = g := by
  have cc : Continuous (fun x => state b (normX b x)) :=
    (chart_cont .up b 0).comp (normX_cont b)
  obtain ⟨C,hC⟩ := (hk.union hj).bddAbove_image cc.norm.continuousOn
  have k := orbit_unique (original_to_state bp hu (fun t => (df t).2))
    (original_to_state bp hu (fun t => (dg t).2)) same (le_max_right C 1)
    (fun t => (hC ⟨_,Or.inl (df t).1,rfl⟩).trans (le_max_left _ _))
    (fun t => (hC ⟨_,Or.inr (dg t).1,rfl⟩).trans (le_max_left _ _))
  funext t
  have e := state_inj bp hu (congrFun k t)
  simpa only [physical_norm bp hu.le] using congrArg (physical b) e

theorem compact_limit {N : ℝ} {x : ℝ → State}
    (h : IsSolution N x) :
    IsCompact (omega4 x) := by
  obtain ⟨B,hB,mem⟩ := sol_box h
  apply hB.of_isClosed_subset
  · exact isClosed_setOfPred_clusterPt
  · intro u hu'
    exact mem_of_late hu' hB.isClosed ((eventually_ge_atTop 0).mono mem)

/-- Conditional global reduction. One nonconvergent forward solution
    supplies the periodic solution. For every other nonconvergent solution,
    its entire limit set contains this same cycle. Local stability at a
    single point on the cycle then suffices for attraction in distance. -/
theorem attraction_reduction {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b)))
    {W : Window} {P : Section → Section} {d : Section → Section → ℝ}
    (entry : EntryTests b) (checks : ReturnTests b W P d) :
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → State,
      IsSolution (nw b) g ∧ (∀ t, g (t+T) = g t) ∧
      Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g 0) ≠ 0 ∧
      (∀ t, InPosOrthant (g t)) ∧
      ∀ y, IsSolution (nw b) y → 0 < U (y 0) → (¬ Tendsto y atTop (𝓝 (eq4 b))) →
        Set.range g ⊆ omega4 y ∧
        (StableAt (nw b) g T → Approaches y g T ∧ omega4 y = g '' Icc 0 T) := by
  obtain ⟨p,_,_,unique,T,ht,g,start,sg,per,nz,hg⟩ :=
    cycle_in_limit hb hu hs h0 nt entry checks
  refine ⟨T,ht,g,sg,per,nz,fun t => (hg t).1,?_⟩
  intro y sy py ny
  obtain ⟨q,hq,eq,_,_,_,f,anchor,_,_,_,hf⟩ :=
    cycle_in_limit hb hu sy py ny entry checks
  rw [unique q hq eq] at anchor
  have same := common_cycle (by linarith : 0 < b) hu (compact_limit sy) (compact_limit hs)
    (fun t => (hf t).2) (fun t => (hg t).2) (anchor.trans start.symm)
  have incl : Set.range g ⊆ omega4 y := by
    rintro _ ⟨v,rfl⟩
    rw [← same]
    exact (hf v).2.1
  refine ⟨incl,?_⟩
  intro stable
  have near := attraction_of_anchor sy stable (incl ⟨0,rfl⟩)
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).2.2.continuousAt)
  exact ⟨near,Subset.antisymm (omega_subset_of_approaches cg near)
    (fun _ hx => incl (image_subset_range _ _ hx))⟩

end
end AGlob.Entry
#print axioms AGlob.Entry.attraction_reduction
