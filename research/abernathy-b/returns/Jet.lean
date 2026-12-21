import Seeds
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Symmetric sampling of a quadratic field on a unit neighbourhood
    bounds both coefficients without estimating second derivatives. -/
theorem Range.coefficients {m : Mode} {b r : ℝ} (a : Range m b r)
    {x : Pt} (hx : ‖x‖ ≤ 2) :
    let F := field m b r
    let v := F x
    ‖linearTerm F x v‖ ≤ 47740 ∧ ‖quadTerm F x v‖ ≤ 14799400 := by
  intro F v
  let l := linearTerm F x v
  let q := quadTerm F x v
  have side (u : ℝ) (hu : |u| = 1/310) :
      ‖u • l + u^2 • q‖ ≤ 154 := by
    have d : ‖u • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,hu]
      have h : ‖v‖ ≤ 310 := a.speed hx
      linarith
    have y : ‖x+u • v‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
    have bound := a.lip y (hx.trans (by norm_num : (2:ℝ) ≤ 3))
    rw [add_sub_cancel_left,field_expansion] at bound
    exact bound.trans (by change 154*‖u • v‖ ≤ 154; linarith)
  have p := side (1/310) (by norm_num)
  have n := side (-(1/310)) (by norm_num)
  rw [neg_smul,neg_sq] at n
  have hl := (norm_sub_le _ _).trans (add_le_add p n)
  have hq := (norm_add_le _ _).trans (add_le_add p n)
  rw [add_sub_add_right_eq_sub,sub_neg_eq_add,← two_smul ℝ,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hl
  rw [add_add_add_comm,add_neg_cancel,zero_add,← two_smul ℝ,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hq
  norm_num at hl hq
  change ‖l‖ ≤ 47740 ∧ ‖q‖ ≤ 14799400
  constructor <;> linarith

def jet (F : Pt → Pt) (x : Pt) (t : ℝ) :=
  x + t • F x + (t^2/2) • linearTerm F x (F x)

theorem jet_deriv (F : Pt → Pt) (x : Pt) (t : ℝ) :
    HasDerivAt (jet F x) (F x + t • linearTerm F x (F x)) t := by
  have d : HasDerivAt (fun u : ℝ => u^2/2) t t := by
    simpa using (((hasDerivAt_id' t).pow 2).div_const 2)
  apply  ((((hasDerivAt_id' t).smul_const (F x)).const_add x).add
    (d.smul_const (linearTerm F x (F x)))).congr_deriv
  simp

theorem Range.jet_error {m : Mode} {b r : ℝ} (a : Range m b r)
    {x : Pt} (hx : ‖x‖ ≤ 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1024)) :
    let F := field m b r
    ‖jet F x t‖ ≤ 5/2 ∧
    ‖F (jet F x t) - (F x + t • linearTerm F x (F x))‖ ≤ 18500000*t^2 := by
  intro F
  let v := F x
  let l := linearTerm F x v
  let q := quadTerm F x v
  let u := x+t • v
  obtain ⟨hl,hq⟩ := a.coefficients hx
  have ts := pow_le_pow_left₀ ht.1 ht.2 2
  have un : ‖u‖ ≤ 7/3 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have sp : ‖v‖ ≤ 310 := a.speed hx
    linarith only [hx,mul_le_mul ht.2 sp (norm_nonneg _) (by norm_num)]
  have delta : ‖jet F x t-u‖ ≤ 23870*t^2 := by
    change ‖u + (t^2/2) • l-u‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have ll : ‖l‖ ≤ 47740 := hl
    linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg t)]
  have jn : ‖jet F x t‖ ≤ 5/2 :=
    (norm_le_norm_sub_add _ u).trans (by linarith only [un,delta,ts])
  refine ⟨jn,?_⟩
  have c : ‖F (jet F x t)-F u‖ ≤ 154*‖jet F x t-u‖ :=
    a.lip (jn.trans (by norm_num)) (un.trans (by norm_num))
  have e : F u - F x = t • l + t^2 • q := field_expansion m b r x v t
  have qe : F u - (F x + t • l) = t^2 • q := by
    rw [← sub_sub,e,add_sub_cancel_left]
  change ‖F (jet F x t) - (F x + t • l)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F u) _).trans
  rw [qe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have qq : ‖q‖ ≤ 14799400 := hq
  linarith only [c,delta,mul_le_mul_of_nonneg_left qq (sq_nonneg t),sq_nonneg t]

/-- The tube budget is a single scalar inequality. It can be decided on
    rational data even though the path and coefficients are real. -/
theorem Range.advance {m : Mode} {b r h ε R : ℝ} (a : Range m b r)
    {x : Pt} (hx : ‖x‖ ≤ 2) (hh : h ∈ Icc (0:ℝ) (1/1024))
    (hr : R ∈ Icc (0:ℝ) (1/2))
    (budget : ε + 18500000*h^3 ≤ (1-154*h)*R) :
    Carries (field m b r) h (Metric.ball x ε)
      (Metric.ball (jet (field m b r) x h) R) := by
  let F := field m b r
  let dp := fun t : ℝ => F x + t • linearTerm F x (F x)
  have hc : 0 ≤ (18500000:ℝ)*h^2 := by positivity
  have res (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖F (jet F x t)-dp t‖ ≤ 18500000*h^2 :=
    (a.jet_error hx ⟨ht.1,ht.2.trans hh.2⟩).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by norm_num))
  have lip (t : ℝ) (ht : t ∈ Icc 0 h) (z : Pt) (hz : ‖z-jet F x t‖ < R) :
      ‖F z-F (jet F x t)‖ ≤ 154*‖z-jet F x t‖ := by
    have jn : ‖jet F x t‖ ≤ 5/2 := (a.jet_error hx ⟨ht.1,ht.2.trans hh.2⟩).1
    exact a.lip ((norm_le_norm_sub_add _ (jet F x t)).trans (by linarith [hr.2]))
      (jn.trans (by norm_num))
  have bud : ε+(154*R+18500000*h^2)*h ≤ R := by linarith only [budget]
  have step := residual_step hh.1 (by norm_num : (0:ℝ) ≤ 154) hc hr.1
    (fun t _ => jet_deriv F x t) res lip bud
  rw [show jet F x 0 = x by simp [jet]] at step
  exact ⟨step.1,fun y dy v hv mem => Metric.ball_subset_ball bud (step.2 y dy v hv mem)⟩

theorem kept_step {m : Mode} {a : Tile} {b r s t : ℝ}
    (hb : 0.87899 ≤ b) (hu : b < 1) (k : Kept m a) (mem : a.contains b r s t)
    (pa : m = .low → 0 < amp b r) :
    let F := field m b r
    let x := input m b r s t
    Carries F (1/32768) (Metric.ball x (1/4194304))
      (Metric.ball (jet F x (1/32768)) (1/1048576)) := by
  obtain ⟨range,hx⟩ := kept_input hb hu k mem pa
  exact range.advance (hx.trans (by norm_num : (1.4:ℝ) ≤ 2)) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num)

end
end AGlob.Entry
#print axioms AGlob.Entry.Range.coefficients
#print axioms AGlob.Entry.Range.jet_error
#print axioms AGlob.Entry.Range.advance
#print axioms AGlob.Entry.kept_step
