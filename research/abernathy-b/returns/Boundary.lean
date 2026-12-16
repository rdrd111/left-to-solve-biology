import Loop
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

variable {N T : ℝ} {x : ℝ → State}

/-- The face at U=0 is forward invariant for nonnegative solutions. -/
theorem face_zero (h : IsSolution N x) (zero : U (x 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) : U (x t) = 0 := by
  let f := fun v => x v 0 * Real.exp (-v)
  let df := fun v => (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (x v) 0 -
    x v 0)*Real.exp (-v)
  have anti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=df) (convex_Ici 0)
      ((sol_cd h 0).mul (by fun_prop : ContinuousOn (fun s : ℝ => Real.exp (-s)) (Ici 0))) ?_ ?_
    · intro v hv
      rw [interior_Ici] at hv
      have d : HasDerivAt f (df v) v := by
        apply ((sol_d h hv 0).fun_mul (hasDerivAt_id' v).neg.exp).congr_deriv
        simp only [df,Pi.neg_apply]; ring
      exact d.hasDerivWithinAt
    · intro v hv
      rw [interior_Ici,mem_Ioi] at hv
      have nn := h.1 v hv.le
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      change x v 0*(1-x v 1-x v 0)-x v 0*x v 3-x v 0*x v 2-x v 0 ≤ 0
      linarith only [mul_nonneg (nn 0) (nn 1),mul_nonneg (nn 0) (nn 2),
        mul_nonneg (nn 0) (nn 3),sq_nonneg (x v 0)]
  have k := anti (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  change x 0 0 = 0 at zero
  have n : x t 0 * Real.exp (-t) ≤ 0 := by simpa [f,zero] using k
  exact le_antisymm (nonpos_of_mul_nonpos_left n (Real.exp_pos _)) (h.1 t ht 0)

theorem periodic_derivative (sol : IsSolution N x) (ht : 0 < T)
    (per : ∀ t, x (t+T) = x t) (t : ℝ) :
    HasDerivAt x (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (x t)) t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
  rw [div_lt_iff₀ ht] at hn
  have p : 0 < t+n*T := by linarith
  have e := ((sol.2 _ p.le).hasDerivAt (Ici_mem_nhds p)).comp_add_const t (n*T)
  simpa only [shift_nat per] using e

theorem stationary_extrema (sol : IsSolution N x) (ht : 0 < T)
    (per : ∀ t, x (t+T) = x t) (i : Fin 4) :
    ∃ l ∈ Icc 0 T, ∃ u ∈ Icc 0 T,
      Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (x l) i = 0 ∧
      Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (x u) i = 0 ∧
      ∀ t, x l i ≤ x t i ∧ x t i ≤ x u i := by
  have d := periodic_derivative sol ht per
  have di (t : ℝ) := hasDerivAt_pi.mp (d t) i
  have ci : Continuous (fun t => x t i) :=
    continuous_iff_continuousAt.mpr (fun t => (di t).continuousAt)
  obtain ⟨l,hl,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) ci.continuousOn
  obtain ⟨u,hu,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) ci.continuousOn
  have ex (t : ℝ) : x l i ≤ x t i ∧ x t i ≤ x u i := by
    obtain ⟨v,hv,eq⟩ := (show x t ∈ x '' Icc 0 T by
      rw [← period_image ht per]; exact ⟨t,rfl⟩)
    rw [← eq]
    exact ⟨minimal hv,maximal hv⟩
  have low : IsLocalMin (fun t => x t i) l := Eventually.of_forall (fun t => (ex t).1)
  have high : IsLocalMax (fun t => x t i) u := Eventually.of_forall (fun t => (ex t).2)
  exact ⟨l,hl,u,hu,low.hasDerivAt_eq_zero (di l),high.hasDerivAt_eq_zero (di u),ex⟩

theorem face_constant (sol : IsSolution N x) (zero : U (x 0) = 0)
    (ht : 0 < T) (per : ∀ t, x (t+T) = x t) : ∀ t, x t = x 0 := by
  have ext := stationary_extrema sol ht per
  have nn (t : ℝ) (i : Fin 4) : 0 ≤ x t i := by
    obtain ⟨v,hv,eq⟩ := (show x t ∈ x '' Icc 0 T by
      rw [← period_image ht per]; exact ⟨t,rfl⟩)
    rw [← eq]; exact sol.1 v hv.1 i
  have hU (t : ℝ) : x t 0 = 0 := by
    obtain ⟨v,hv,eq⟩ := (show x t ∈ x '' Icc 0 T by
      rw [← period_image ht per]; exact ⟨t,rfl⟩)
    rw [← eq]; exact face_zero sol zero hv.1
  obtain ⟨_,_,u,_,_,iu,im⟩ := ext 1
  have hI (t : ℝ) : x t 1 = 0 := by
    change x u 0*x u 3 - 1*x u 1*x u 2 - δ_I*x u 1 = 0 at iu
    rw [hU] at iu
    unfold δ_I at iu
    linarith only [iu,nn t 1,(im t).2,mul_nonneg (nn u 1) (nn u 2)]
  obtain ⟨_,_,v,_,_,ev,em⟩ := ext 2
  have hE (t : ℝ) : x t 2 = 0 := by
    change c*x v 1-δ_E*x v 2 = 0 at ev
    rw [hI] at ev
    unfold δ_E at ev
    linarith only [ev,nn t 2,(em t).2]
  obtain ⟨l,_,s,_,vl,vs,vm⟩ := ext 3
  change N+α*δ_I*x l 1-δ_V*x l 3 = 0 at vl
  change N+α*δ_I*x s 1-δ_V*x s 3 = 0 at vs
  rw [hI] at vl vs
  unfold δ_V at vl vs
  intro t
  funext i
  fin_cases i
  · exact (hU t).trans (hU 0).symm
  · exact (hI t).trans (hI 0).symm
  · exact (hE t).trans (hE 0).symm
  · change x t 3 = x 0 3
    linarith only [vl,vs,(vm t).1,(vm t).2,(vm 0).1,(vm 0).2]

theorem periodic_data (sol : IsSolution N x) (ht : 0 < T)
    (per : ∀ t, x (t+T) = x t) (varies : ∃ t, x t ≠ x 0) :
    PeriodicData N T x := by
  refine ⟨sol,?_,ht,per,varies⟩
  rcases (show 0 ≤ U (x 0) from sol.1 0 le_rfl 0).eq_or_lt with e|p
  · obtain ⟨v,hv⟩ := varies
    exact (hv (face_constant sol e.symm ht per v)).elim
  · exact p

end
end AGlob.Entry
#print axioms AGlob.Entry.face_constant
