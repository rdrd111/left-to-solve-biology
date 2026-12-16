import Predictor
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem coord_le (x : Pt) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

private theorem mul_mag {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem kon_mag (x : Pt) : |kon x| ≤ 3*‖x‖ := by
  have hk : |kk| ≤ 1 := by norm_num [kk,ee]
  have hm : |mm| ≤ 1 := by norm_num [mm,kk,gg,ee,dd,ff]
  unfold kon
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add
    (mul_mag hk (coord_le x 1)) (coord_le x 2))) (mul_mag hm (coord_le x 3))).trans
  linarith

/-- Uniform in the additive shift. The maximum row sum for the nonlinear
    second component is bounded by 2*(14+1)*K + 4. -/
theorem rhs_lip (b : ℝ) {x y : Pt} {K : ℝ} (hk : 1 ≤ K)
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    ‖rhs b x - rhs b y‖ ≤ (30*K+4)*‖x-y‖ := by
  have kn : 0 ≤ K := by linarith
  have dn := norm_nonneg (x-y)
  have kd := mul_nonneg kn dn
  have d1 := mul_le_mul_of_nonneg_right hk dn
  have dx (i : Fin 4) : |x i - y i| ≤ ‖x-y‖ := coord_le (x-y) i
  have ax (i : Fin 4) := (coord_le x i).trans hx
  have ay (i : Fin 4) := (coord_le y i).trans hy
  have cross (i j : Fin 4) : |x i*x j-y i*y j| ≤ 2*K*‖x-y‖ := by
    rw [show x i*x j-y i*y j = x i*(x j-y j)+(x i-y i)*y j by ring]
    apply ((abs_add_le _ _).trans (add_le_add (mul_mag (ax i) (dx j))
      (mul_mag (dx i) (ay j)))).trans
    linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i <;> simp only [Pi.sub_apply,Real.norm_eq_abs] <;> simp [rhs]
  · have kl : |kon (x-y)| ≤ 3*‖x-y‖ := kon_mag _
    have ky := (kon_mag y).trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 3))
    rw [show x 0 * (1 - x 0 - kon x) - y 0 * (1 - y 0 - kon y) =
      (x 0-y 0) - (x 0*x 0-y 0*y 0) -
        (x 0*kon (x-y)+(x 0-y 0)*kon y) by simp [kon]; ring]
    apply ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (dx 0) (cross 0 0)))
      ((abs_add_le _ _).trans (add_le_add (mul_mag (ax 0) kl) (mul_mag (dx 0) ky))))).trans
    linarith
  · have g : |gg| ≤ 14 := by norm_num [gg,dd,ff]
    have d : |dd| ≤ 4 := by norm_num [dd]
    rw [show gg*x 3*x 0-(dd+x 2)*x 1-(gg*y 3*y 0-(dd+y 2)*y 1) =
      gg*(x 3*x 0-y 3*y 0)-(dd*(x 1-y 1)+(x 2*x 1-y 2*y 1)) by ring]
    apply ((abs_sub _ _).trans (add_le_add (mul_mag g (cross 3 0))
      ((abs_add_le _ _).trans (add_le_add (mul_mag d (dx 1)) (cross 2 1))))).trans
    linarith
  · rw [show ee*(x 1-x 2)-ee*(y 1-y 2) = ee*((x 1-y 1)-(x 2-y 2)) by ring]
    apply (mul_mag (show |ee| ≤ 2 by norm_num [ee])
      ((abs_sub _ _).trans (add_le_add (dx 1) (dx 2)))).trans
    linarith
  · rw [show ff*(x 1-x 3+shiftQ b)-ff*(y 1-y 3+shiftQ b) =
      ff*((x 1-y 1)-(x 3-y 3)) by ring]
    apply (mul_mag (show |ff| ≤ 8 by norm_num [ff])
      ((abs_sub _ _).trans (add_le_add (dx 1) (dx 3)))).trans
    linarith

/-- The factor used to scale deviations cancels exactly. This avoids
    division by a lower bound for the trough amplitude. -/
theorem chart_lip {m : Mode} {b r K : ℝ} (bp : 0 < b)
    (pa : m = .low → 0 < amp b r) (hk : 1 ≤ K) {x y : Pt}
    (hx : ‖decode m b r x‖ ≤ K) (hy : ‖decode m b r y‖ ≤ K) :
    ‖field m b r x - field m b r y‖ ≤ (30*K+4)*‖x-y‖ := by
  cases m with
  | up => exact rhs_lip b hk hx hy
  | low =>
    have rel (z : Pt) : rhs b (decode .low b r z) = amp b r • field .low b r z :=
      funext (rhs_scaled bp r z)
    have sub : decode .low b r x - decode .low b r y = amp b r • (x-y) := by
      funext i
      simp [decode,mul_sub]
    have w := rhs_lip b hk hx hy
    rw [rel,rel,← smul_sub,sub,norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (pa rfl),mul_left_comm (30*K+4)] at w
    exact (mul_le_mul_iff_right₀ (pa rfl)).mp w

structure Range (m : Mode) (b r : ℝ) : Prop where
  lower : 0.87899 ≤ b
  upper : b < 1
  scale : m = .low → 0 < amp b r ∧ amp b r ≤ 1

variable {m : Mode} {b r : ℝ}
theorem Range.pos (a : Range m b r) : 0 < b := by linarith [a.lower]

theorem param_bounds (hb : 0.87899 ≤ b) (hu : b < 1) :
    pw b ∈ Icc (0:ℝ) 1 ∧ qw b ∈ Icc (0:ℝ) 1 ∧ vR b ∈ Icc (0:ℝ) 2 ∧
    shiftQ b ∈ Icc (0:ℝ) (1/4) ∧ vR b = qw b + shiftQ b := by
  have bp : 0 < b := by linarith
  have qp := qw_pos bp hu.le
  have ql := (qw_lt_one bp hu.le).le
  have vp : 0 < qw b/b := div_pos qp bp
  have vl : qw b/b ≤ 2 := (div_le_iff₀ bp).mpr (by linarith)
  have pl : pw b ≤ 1 := by
    have := pqi_sum bp
    linarith [mul_pos (add_pos zero_lt_one kk_pos) qp,mul_pos mm_pos vp]
  have hv : qw b/b = vR b := by unfold qw vR; field_simp
  have eq : vR b = qw b + shiftQ b := by
    rw [← hv,shiftQ]
    field_simp
    ring
  refine ⟨⟨(pw_pos bp).le,pl⟩,⟨qp.le,ql⟩,hv ▸ (show qw b/b ∈ Icc (0:ℝ) 2 from
    ⟨vp.le,vl⟩),⟨(mul_pos (sub_pos.mpr hu) vp).le,?_⟩,eq⟩
  unfold shiftQ
  linarith [mul_le_mul_of_nonneg_left vl (sub_nonneg.mpr hu.le)]

theorem Range.decoded (a : Range m b r) {x : Pt} (hx : ‖x‖ ≤ 3) :
    ‖decode m b r x‖ ≤ 5 := by
  cases m with
  | up => exact hx.trans (by norm_num)
  | low =>
    obtain ⟨p,q,v,_⟩ := param_bounds a.lower a.upper
    have ce : ‖center b‖ ≤ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      fin_cases i <;> simp [center,Real.norm_eq_abs,abs_le] <;>
        constructor <;> linarith [p.1,p.2,q.1,q.2,v.1,v.2]
    change ‖center b + amp b r • x‖ ≤ 5
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (a.scale rfl).1]
    linarith [mul_le_mul (a.scale rfl).2 hx (norm_nonneg _) zero_le_one]

theorem Range.lip (a : Range m b r) {x y : Pt} (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) :
    ‖field m b r x - field m b r y‖ ≤ 154*‖x-y‖ := by
  have k := chart_lip a.pos (fun h => (a.scale h).1) (by norm_num : (1:ℝ) ≤ 5)
    (a.decoded hx) (a.decoded hy)
  norm_num at k
  exact k

theorem Range.speed (a : Range m b r) {x : Pt} (hx : ‖x‖ ≤ 2) :
    ‖field m b r x‖ ≤ 310 := by
  have k := a.lip (hx.trans (by norm_num : (2:ℝ) ≤ 3)) (by simp : ‖(0:Pt)‖ ≤ 3)
  rw [sub_zero] at k
  have z : ‖field m b r 0‖ ≤ 2 := by
    have hs := (param_bounds a.lower a.upper).2.2.2.1
    have bound : |ff*shiftQ b| ≤ 2 := by
      have l := mul_mag (show |ff| ≤ 8 by norm_num [ff])
        (show |shiftQ b| ≤ 1/4 by rw [abs_of_nonneg hs.1]; exact hs.2)
      linarith
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    cases m <;> fin_cases i <;> simp [field,scaled,rhs,kon,Real.norm_eq_abs]
    simpa only [abs_mul] using bound
  exact (norm_le_norm_sub_add _ (field m b r 0)).trans (by linarith)
end
end AGlob.Entry
#print axioms AGlob.Entry.rhs_lip
#print axioms AGlob.Entry.Range.lip
#print axioms AGlob.Entry.Range.speed
