import Tube
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The linear predictor has a residual of degree at most two. We recover
    its coefficients from the field at the centre and two offsets. -/
def linearTerm (F : Pt → Pt) (x v : Pt) : Pt :=
  (1/2 : ℝ) • (F (x+v) - F (x-v))
def quadTerm (F : Pt → Pt) (x v : Pt) : Pt :=
  (1/2 : ℝ) • (F (x+v) + F (x-v)) - F x

theorem field_expansion (m : Mode) (b r : ℝ) (x v : Pt) (t : ℝ) :
    let F := field m b r
    F (x+t • v) - F x = t • linearTerm F x v + t^2 • quadTerm F x v := by
  funext i
  cases m <;> fin_cases i <;>
    simp [linearTerm,quadTerm,field,scaled,rhs,kon] <;> ring

theorem predictor_step {m : Mode} {b r h R L ε : ℝ} (x : Pt)
    (hh : 0 ≤ h) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    let F := field m b r
    let v := F x
    let p := fun t : ℝ => x+t • v
    let D := h*‖linearTerm F x v‖ + h^2*‖quadTerm F x v‖
    (∀ t ∈ Icc 0 h, ∀ z, ‖z-p t‖ < R → ‖F z-F (p t)‖ ≤ L*‖z-p t‖) →
    ε+(L*R+D)*h ≤ R →
    Carries F h (Metric.ball x ε) (Metric.ball (p h) (ε+(L*R+D)*h)) := by
  intro F v p D lip budget
  have hd : 0 ≤ D := add_nonneg (mul_nonneg hh (norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have path (t : ℝ) (_ : t ∈ Icc 0 h) : HasDerivAt p v t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have res (t : ℝ) (ht : t ∈ Icc 0 h) : ‖F (p t)-v‖ ≤ D := by
    have e : F (p t)-v = t • linearTerm F x v + t^2 • quadTerm F x v :=
      field_expansion m b r x v t
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1,
      abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (norm_nonneg _))
  have c := residual_step hh hl hd hr path res lip budget
  rw [show p 0 = x by simp [p]] at c
  exact c
end
end AGlob.Entry
#print axioms AGlob.Entry.field_expansion
#print axioms AGlob.Entry.predictor_step
