/-
A locally attracting periodic orbit for an explicit parameter in the
Abernathy–Abernathy–Stevens system, by rdrd111 with Codex (GPT-6).
Extended amplitude certificate. Main theorem AGlob.Entry.Rotor.Family.Big.family_cycles. The result is local.
The preliminary theorems below reuse the author's desk candidate #11213.
Model definitions from @brightburrow in PR #10. Characteristic polynomial
calculation from @Sy-Zhang in PR #219. The threshold proof follows
rdrd111's previous work on part (a), PR #502 and desk #6341.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- State vector `(U, I, E, V)` represented as `Fin 4 → ℝ`. -/
abbrev State := Fin 4 → ℝ

/-- Uninfected tumor cells `U`. -/
def U (x : State) : ℝ := x 0

/-- Infected tumor cells `I`. -/
def I (x : State) : ℝ := x 1

/-- Immune effector cells `E`. -/
def E (x : State) : ℝ := x 2

/-- Oncolytic virus population `V`. -/
def V (x : State) : ℝ := x 3

/-- Parameter `γ = 1`. -/
def γ : ℝ := 1

/-- Parameter `δ_I = 3.22581`. -/
noncomputable def δ_I : ℝ := 322581 / 100000

/-- Parameter `c = 13579.6`. -/
noncomputable def c : ℝ := 135796 / 10

/-- Parameter `δ_E = 1.12903`. -/
noncomputable def δ_E : ℝ := 112903 / 100000

/-- Parameter `α = 30.1451`. -/
noncomputable def α : ℝ := 301451 / 10000

/-- Parameter `δ_V = 7.41935`. -/
noncomputable def δ_V : ℝ := 741935 / 100000

/-- The nondimensional Abernathy-Abernathy-Stevens (2020) vector field at infusion rate `N`. -/
noncomputable def rhs (N : ℝ) (x : State) : State
  | 0 => U x * (1 - I x - U x) - U x * V x - U x * E x
  | 1 => U x * V x - γ * I x * E x - δ_I * I x
  | 2 => c * I x - δ_E * E x
  | 3 => N + α * δ_I * I x - δ_V * V x

/-- Membership in the nonnegative orthant `ℝ⁴_{≥ 0}`. -/
def InNonnegOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 ≤ x k

/-- Membership in the strictly positive orthant `ℝ⁴_{> 0}`. -/
def InPosOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 < x k

/-- A strictly positive equilibrium `P*` of the ODE at infusion rate `N`. -/
def IsPosEquilibrium (N : ℝ) (P : State) : Prop :=
  InPosOrthant P ∧ rhs N P = 0

/-- A forward-global nonnegative solution of `x'(t) = rhs N (x(t))` for `t ≥ 0`. -/
def IsSolution (N : ℝ) (x : ℝ → State) : Prop :=
  (∀ t : ℝ, 0 ≤ t → InNonnegOrthant (x t)) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (rhs N (x t)) (Set.Ici 0) t)

end Bio.oncolytic_virotherapy_abernathy_conjecture

namespace AGlob
set_option maxHeartbeats 3200000
abbrev Pt := Fin 4 → ℝ

noncomputable def dd : ℝ := 322581 / 100000
noncomputable def ee : ℝ := 112903 / 100000
noncomputable def ff : ℝ := 741935 / 100000
noncomputable def kk : ℝ := ee / (135796 / 10)
noncomputable def gg : ℝ := 301451 / 10000 * dd / ff
noncomputable def mm : ℝ := kk * gg
noncomputable def cw (u : ℝ) := dd*mm + (dd*(1+kk)+1)*u
noncomputable def lw (u : ℝ) := gg*mm + gg*(1+kk)*u + u*u
noncomputable def pw (u : ℝ) := u*cw u / lw u
noncomputable def qw (u : ℝ) := u*(gg-dd*u) / lw u
noncomputable def nw (u : ℝ) := ff*mm*(gg-dd*u)*(1-u) / lw u
noncomputable def ell (u : ℝ) := pw u + qw u * (1+kk+mm)
noncomputable def kon (v : Pt) : ℝ := kk*v 1 + v 2 + mm*v 3

theorem dd_pos : 0 < dd := by norm_num [dd]
theorem ee_pos : 0 < ee := by norm_num [ee]
theorem ff_pos : 0 < ff := by norm_num [ff]
theorem gg_pos : 0 < gg := by norm_num [gg,dd,ff]
theorem kk_pos : 0 < kk := by norm_num [kk,ee]
theorem mm_pos : 0 < mm := by norm_num [mm,kk,ee,gg,dd,ff]

theorem dd_lt_gg : dd < gg := by norm_num [gg,dd,ff]
theorem one_lt_dd : 1 < dd := by norm_num [dd]
theorem cw_pos {b : ℝ} (hb : 0 ≤ b) : 0 < cw b :=
  add_pos_of_pos_of_nonneg (mul_pos dd_pos mm_pos)
    (mul_nonneg (add_pos (mul_pos dd_pos (add_pos zero_lt_one kk_pos)) zero_lt_one).le hb)
theorem lw_pos {b : ℝ} (hb : 0 ≤ b) : 0 < lw b :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos gg_pos mm_pos)
    (mul_nonneg (mul_pos gg_pos (add_pos zero_lt_one kk_pos)).le hb)) (mul_self_nonneg _)
theorem gd_pos {b : ℝ} (hb : b ≤ 1) : 0 < gg-dd*b :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right dd_pos.le hb) dd_lt_gg)
theorem pw_pos {b : ℝ} (hb : 0 < b) : 0 < pw b :=
  div_pos (mul_pos hb (cw_pos hb.le)) (lw_pos hb.le)
theorem qw_pos {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : 0 < qw b :=
  div_pos (mul_pos hb (gd_pos hb')) (lw_pos hb.le)
theorem pq_rel {b : ℝ} (hb : 0 ≤ b) : gg*pw b = b*(dd+qw b) := by
  have hw := (lw_pos hb).ne'
  unfold pw qw
  field_simp
  unfold lw cw
  ring
theorem ell_n {b : ℝ} (hb : 0 ≤ b) : ell b = 1 - nw b / ff := by
  have hw := (lw_pos hb).ne'
  have hf := ff_pos.ne'
  unfold ell pw qw nw
  field_simp
  unfold lw cw
  ring
theorem pqi_sum {b : ℝ} (hb : 0 < b) :
    pw b + (1+kk)*qw b + mm*(qw b/b) = 1 := by
  have hw := (lw_pos hb.le).ne'
  unfold pw qw
  field_simp
  unfold lw cw
  ring
theorem qw_lt_one {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : qw b < 1 := by
  have hq := qw_pos hb hb'
  nlinarith only [pqi_sum hb,pw_pos hb,mul_pos mm_pos (div_pos hq hb),mul_pos kk_pos hq]
theorem ell_pos {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : 0 < ell b :=
  add_pos (pw_pos hb) (mul_pos (qw_pos hb hb') (add_pos (add_pos zero_lt_one kk_pos) mm_pos))
theorem nw_pos {b : ℝ} (hb : 0 ≤ b) (h : b < 1) : 0 < nw b :=
  div_pos (mul_pos (mul_pos (mul_pos ff_pos mm_pos) (gd_pos h.le)) (sub_pos.mpr h)) (lw_pos hb)

theorem ell_le {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) : ell b ≤ 1 := by
  rw [ell_n hb]
  exact sub_le_self _ (div_nonneg (div_nonneg
    (mul_nonneg (mul_pos (mul_pos ff_pos mm_pos) (gd_pos hu)).le
    (sub_nonneg.mpr hu)) (lw_pos hb).le) ff_pos.le)

noncomputable def gain (b : ℝ) (x : Pt) := ell b-pw b*x 0-qw b*kon x
noncomputable def fy (b : ℝ) (x : Pt) :=
  (dd+qw b)*x 0*(1-b+b*x 3) - (dd+qw b*x 2)*x 1
noncomputable def flow (b : ℝ) (x : Pt) : Pt :=
  ![x 0*gain b x,fy b x,ee*(x 1-x 2),ff*(x 1-x 3)]
end AGlob

namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 3000000

noncomputable def scaleX (b : ℝ) : Pt :=
  ![pw b,kk*qw b,qw b,mm*qw b]
noncomputable def offsetX (b : ℝ) : Pt := ![0,0,0,nw b/ff]
noncomputable def physical (b : ℝ) (x : Pt) : Pt :=
  fun i => scaleX b i*x i+offsetX b i
noncomputable def normX (b : ℝ) (x : Pt) : Pt :=
  fun i => (x i-offsetX b i)/scaleX b i
noncomputable def unit4 : Pt := fun _ => 1
noncomputable def eq4 (b : ℝ) := physical b unit4

theorem scale_pos {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (i : Fin 4) : 0 < scaleX b i := by
  have q := qw_pos hb hu
  fin_cases i
  · exact pw_pos hb
  · exact mul_pos kk_pos q
  · exact q
  · exact mul_pos mm_pos q
theorem physical_norm {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (x : Pt) :
    physical b (normX b x) = x := by
  funext i
  unfold physical normX
  rw [mul_div_cancel₀ _ (scale_pos hb hu i).ne',sub_add_cancel]

theorem n_shift {b : ℝ} (hb : 0 < b) :
    nw b/ff = mm*(qw b/b-qw b) := by
  have hw := (lw_pos hb.le).ne'
  have hf := ff_pos.ne'
  unfold nw qw
  field_simp
theorem pmq {b : ℝ} (hb : 0 < b) :
    pw b*(mm*qw b) = kk*qw b*(dd+qw b)*b := by
  unfold mm
  linear_combination kk*qw b*(pq_rel hb.le)
theorem pshift {b : ℝ} (hb : 0 < b) :
    pw b*(nw b/ff) = kk*qw b*(dd+qw b)*(1-b) := by
  rw [n_shift hb]
  field_simp
  linear_combination (1-b)*pmq hb

theorem ak : α*δ_I = ff*gg := by norm_num [α,δ_I,gg,dd,ff]
theorem ck : c*kk = ee := by norm_num [c,kk,ee]
theorem scale_field {b : ℝ} (hb : 0 < b) (x : Pt) (i : Fin 4) :
    rhs (nw b) (physical b x) i = scaleX b i*flow b x i := by
  have hf : 0 < ff := ff_pos
  fin_cases i <;> simp [rhs,physical,U,I,E,V,scaleX,offsetX,γ,flow]
  · unfold gain kon
    rw [ell_n hb.le]
    ring
  · unfold fy
    change _ - dd * _ = _
    linear_combination (x 0*x 3)*pmq hb + x 0*pshift hb
  · change c*_ - ee*_ = _
    linear_combination (qw b*x 1)*ck
  · rw [ak]
    change _ - ff*_ = _
    unfold mm
    field_simp
    ring

theorem eq_pos {b : ℝ} (hb : 0 < b) (hu : b < 1) :
    IsPosEquilibrium (nw b) (eq4 b) := by
  constructor
  · intro i
    have e : 0 ≤ offsetX b i := by
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact (div_pos (nw_pos hb.le hu) ff_pos).le
    exact add_pos_of_pos_of_nonneg (mul_pos (scale_pos hb hu.le i) zero_lt_one) e
  · funext i
    rw [eq4,scale_field hb]
    have h : flow b unit4 i = 0 := by
      fin_cases i <;> simp [flow,gain,ell,kon,unit4,fy]; ring
    rw [h,mul_zero]
    rfl
end AGlob

namespace AGlob
noncomputable section
def shiftQ (b : ℝ) := (1-b)*(qw b/b)
def physW (b : ℝ) (x : Pt) := shiftQ b + qw b*x 3
def Uc (b : ℝ) (x : Pt) := pw b*x 0

end
end AGlob

namespace AGlob.Entry
open Bio.oncolytic_virotherapy_abernathy_conjecture Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

def state (b : ℝ) (x : Pt) : Pt :=
  ![Uc b x, qw b*x 1, qw b*x 2, physW b x]

def rhs (b : ℝ) (x : Pt) : Pt :=
  ![x 0*(1-x 0-kon x),gg*x 3*x 0-(dd+x 2)*x 1,
    ee*(x 1-x 2),ff*(x 1-x 3+shiftQ b)]

theorem rhs_state {b : ℝ} (bp : 0 < b) (x : Pt) (i : Fin 4) :
    rhs b (state b x) i = (if i = 0 then pw b else qw b)*flow b x i := by
  have hv : b*(qw b/b) = qw b := mul_div_cancel₀ _ bp.ne'
  have he := pqi_sum bp
  have hg := pq_rel bp.le
  fin_cases i <;> simp [rhs,state,Uc,physW,flow,gain,ell,kon,fy,shiftQ]
  · linear_combination -(pw b*x 0)*he + (pw b*x 0*mm)*hv
  · rw [show gg*((1-b)*(qw b/b)+qw b*x 3)*(pw b*x 0) =
        gg*pw b*x 0*((1-b)*(qw b/b)+qw b*x 3) by ring,hg]
    linear_combination (dd+qw b)*x 0*(1-b)*hv
  · ring
  · ring


theorem rhs_continuous (b : ℝ) : Continuous (rhs b) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rhs,kon] <;> fun_prop
end
end AGlob.Entry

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

def loss (x : Pt) : Pt := ![x 0 + kon x-1,dd+x 2,ee,ff]

end
end AGlob.Entry

namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Motion in the coordinates (U,Y,Z,W) on a closed interval. -/
def Walk (b : ℝ) (x : ℝ → Pt) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (rhs b (x t)) (Icc 0 T) t

def Ahead (b : ℝ) (x : ℝ → Pt) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (rhs b (x t)) (Ici 0) t

variable {b T H : ℝ} {x y : ℝ → Pt}

theorem Ahead.walk (a : Ahead b x) (t : ℝ) : Walk b x t :=
  fun s hs => (a s hs.1).mono Icc_subset_Ici_self

theorem Ahead.shift (a : Ahead b x) {u : ℝ} (hu : 0 ≤ u) :
    Ahead b (fun t => x (u+t)) := by
  intro t ht
  have move : MapsTo (fun s => u+s) (Ici 0) (Ici 0) := fun _ h => add_nonneg hu h
  have d := (a _ (add_nonneg hu ht)).scomp t
    (((hasDerivAt_id' t).const_add u).hasDerivWithinAt) move
  rw [one_smul] at d
  exact d

theorem Walk.cont (a : Walk b x T) : ContinuousOn x (Icc 0 T) :=
  fun t ht => (a t ht).continuousWithinAt

theorem Walk.right (a : Walk b x T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (rhs b (x t)) (Ici t) t := by
  apply (a t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio T,Iio_mem_nhds ht.2,fun _ h => ⟨ht.1.trans h.2,le_of_lt h.1⟩⟩

/-- Gronwall comparison until the prescribed time, given bounds on
    [0,T). No a priori estimate at the right endpoint is used. -/
theorem Walk.estimate (a : Walk b x H) (d : Walk b y H)
    {K : ℝ} (hk : 1 ≤ K) (hp : 0 ≤ T) (th : T ≤ H)
    (bound : ∀ t ∈ Ico 0 T, ‖x t‖ ≤ K ∧ ‖y t‖ ≤ K) :
    dist (x T) (y T) ≤ dist (x 0) (y 0) * Real.exp ((30*K+4)*T) := by
  have sub : Icc (0:ℝ) T ⊆ Icc 0 H := Icc_subset_Icc_right th
  have sub' : Ico (0:ℝ) T ⊆ Ico 0 H :=
    fun _ ht => ⟨ht.1,lt_of_lt_of_le ht.2 th⟩
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun t => x t-y t) (f':=fun t => rhs b (x t)-rhs b (y t))
    (K:=30*K+4) (ε:=0) (δ:=‖x 0-y 0‖)
    ((a.cont.mono sub).sub (d.cont.mono sub))
    (fun t ht => (a.right (sub' ht)).sub (d.right (sub' ht))) le_rfl
    (fun t ht => by rw [add_zero]; exact rhs_lip b hk (bound t ht).1 (bound t ht).2)
    T (right_mem_Icc.mpr hp)
  simpa only [dist_eq_norm,gronwallBound_ε0,sub_zero] using e

theorem Walk.unique (a : Walk b x T) (d : Walk b y T)
    (init : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image a.cont.norm
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image d.cont.norm
  intro v hv
  have est := a.estimate d (le_max_left 1 (max A B)) hv.1 hv.2 (by
    intro t ht
    have mem : t ∈ Icc 0 T := ⟨ht.1,ht.2.le.trans hv.2⟩
    exact ⟨(hA ⟨t,mem,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB ⟨t,mem,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  simpa [init] using est

end
end AGlob.Entry

namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- Linear change of units from (U,Y,Z,W) to the original coordinates. -/
def factor : Pt := ![1,kk,1,mm]
def restore (x : Pt) : State := fun i => factor i*x i
def encode (x : State) : Pt := fun i => x i/factor i

theorem factor_pos (i : Fin 4) : 0 < factor i := by
  fin_cases i
  · exact zero_lt_one
  · exact kk_pos
  · exact zero_lt_one
  · exact mm_pos

theorem factor_le (i : Fin 4) : factor i ≤ 1 := by
  fin_cases i <;> norm_num [factor,kk,mm,ee,gg,dd,ff]

theorem restore_encode (x : Pt) : restore (encode x) = x :=
  funext (fun i => mul_div_cancel₀ _ (factor_pos i).ne')

theorem encode_restore (x : Pt) : encode (restore x) = x :=
  funext (fun i => mul_div_cancel_left₀ _ (factor_pos i).ne')

theorem encode_cont : Continuous encode := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).div_const _

theorem restore_dist (x y : Pt) : dist (restore x) (restore y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖factor i*x i-factor i*y i‖ ≤ _
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (factor_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (factor_le i)).trans (coord_le (x-y) i)

variable {b : ℝ}

theorem restore_state (bp : 0 < b) (x : Pt) : restore (state b x) = physical b x := by
  have shift : nw b/ff = mm*shiftQ b := by
    rw [n_shift bp,shiftQ]
    field_simp
  funext i
  fin_cases i <;> simp [restore,state,physical,factor,scaleX,offsetX,Uc,physW,shift] <;> ring

theorem encode_eq (bp : 0 < b) (hu : b < 1) (x : State) :
    encode x = state b (normX b x) := by
  have e := restore_state bp (normX b x)
  rw [physical_norm bp hu.le] at e
  exact (congrArg encode e.symm).trans (encode_restore _)

theorem restore_field (bp : 0 < b) (hu : b < 1) (x : Pt) :
    Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (restore x) =
      restore (rhs b x) := by
  have e : state b (normX b (restore x)) = x :=
    (encode_eq bp hu _).symm.trans (encode_restore _)
  generalize normX b (restore x) = u at e
  rw [← e,restore_state bp]
  funext i
  rw [scale_field bp]
  change _ = factor i * rhs b (state b u) i
  rw [rhs_state bp]
  fin_cases i <;> simp [scaleX,factor] <;> ring

theorem encode_forward (bp : 0 < b) (hu : b < 1) {x : ℝ → State}
    (a : IsSolution (nw b) x) : Ahead b (fun t => encode (x t)) := by
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply ((hasDerivWithinAt_pi.mp (a.2 t ht) i).div_const (factor i)).congr_deriv
  have e := restore_field bp hu (encode (x t))
  rw [restore_encode] at e
  rw [e]
  exact mul_div_cancel_left₀ _ (factor_pos i).ne'


end
end AGlob.Entry

/- Jacobian and threshold definitions from @brightburrow, PR #10. -/
namespace Bio.oncolytic_virotherapy_abernathy_conjecture
/-- The exact Jacobian matrix `D(rhs N)(P)` (independent of `N`). -/
noncomputable def jacobian (P : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - I P - 2 * U P - V P - E P, -U P,               -U P,       -U P;
     V P,                           -γ * E P - δ_I,     -γ * I P,    U P;
     0,                              c,                 -δ_E,        0;
     0,                              α * δ_I,            0,         -δ_V]

/-- Routh-Hurwitz Hopf expression `a_3 * a_2 * a_1 - (a_1^2 + a_3^2 * a_0)` for the monic
characteristic polynomial `det(λ I - J(P)) = λ^4 + a_3 λ^3 + a_2 λ^2 + a_1 λ + a_0`. -/
noncomputable def routhHurwitz (P : State) : ℝ :=
  let p := (jacobian P).charpoly
  let a₀ := p.coeff 0
  let a₁ := p.coeff 1
  let a₂ := p.coeff 2
  let a₃ := p.coeff 3
  a₃ * a₂ * a₁ - (a₁ ^ 2 + a₃ ^ 2 * a₀)

/-- `N₀ ∈ (0, δ_V)` is the smallest positive root of `a_3 a_2 a_1 = a_1^2 + a_3^2 a_0`
evaluated at the positive equilibrium `P*(N₀)`. -/
def IsHopfThreshold (N₀ : ℝ) : Prop :=
  0 < N₀ ∧ N₀ < δ_V ∧
  (∃ P : State, IsPosEquilibrium N₀ P ∧ routhHurwitz P = 0) ∧
  (∀ N' : ℝ, 0 < N' → N' < N₀ → ∀ P : State, IsPosEquilibrium N' P → routhHurwitz P ≠ 0)
end Bio.oncolytic_virotherapy_abernathy_conjecture
namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 6000000
/- The sparse characteristic-polynomial reduction is due to @Sy-Zhang, PR #219. -/
theorem det4 {R : Type*} [CommRing R]
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) :
    Matrix.det !![a00, a01, a02, a03; a10, a11, a12, a13; a20, a21, a22, a23; a30, a31, a32, a33]
      = a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31)
            + a13 * (a21 * a32 - a22 * a31))
        - a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30)
            + a13 * (a20 * a32 - a22 * a30))
        + a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30)
            + a13 * (a20 * a31 - a21 * a30))
        - a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30)
            + a12 * (a20 * a31 - a21 * a30)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

open Polynomial in
theorem charmatrix_sparse (m00 m01 m02 m03 m10 m11 m12 m13 m21 m22 m31 m33 : ℝ) :
    (!![m00, m01, m02, m03; m10, m11, m12, m13; 0, m21, m22, 0; 0, m31, 0, m33] :
        Matrix (Fin 4) (Fin 4) ℝ).charmatrix
      = !![X - C m00, -C m01, -C m02, -C m03; -C m10, X - C m11, -C m12, -C m13;
           0, -C m21, X - C m22, 0; 0, -C m31, 0, X - C m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

open Polynomial in
/-- The characteristic polynomial of a matrix with the sparsity pattern of the Jacobian. -/
theorem charpoly_sparse (m00 m01 m02 m03 m10 m11 m12 m13 m21 m22 m31 m33 : ℝ) :
    (!![m00, m01, m02, m03; m10, m11, m12, m13; 0, m21, m22, 0; 0, m31, 0, m33] :
        Matrix (Fin 4) (Fin 4) ℝ).charpoly
      = X ^ 4 + C (-m00 - m11 - m22 - m33) * X ^ 3
        + C (m00*m11 + m00*m22 + m00*m33 - m01*m10 + m11*m22 + m11*m33 - m12*m21 - m13*m31 + m22*m33) * X ^ 2
        + C (-m00*m11*m22 - m00*m11*m33 + m00*m12*m21 + m00*m13*m31 - m00*m22*m33 + m01*m10*m22
      + m01*m10*m33 - m02*m10*m21 - m03*m10*m31 - m11*m22*m33 + m12*m21*m33 + m13*m22*m31) * X
        + C (m00*m11*m22*m33 - m00*m12*m21*m33 - m00*m13*m22*m31 - m01*m10*m22*m33
      + m02*m10*m21*m33 + m03*m10*m22*m31) := by
  rw [Matrix.charpoly, charmatrix_sparse, det4]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

open Polynomial in
theorem quartic_coeff_zero (a3 a2 a1 a0 : ℝ) :
    (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : ℝ[X]).coeff 0 = a0 := by
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]

open Polynomial in
theorem quartic_coeff_one (a3 a2 a1 a0 : ℝ) :
    (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : ℝ[X]).coeff 1 = a1 := by
  simp [Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

open Polynomial in
theorem quartic_coeff_two (a3 a2 a1 a0 : ℝ) :
    (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : ℝ[X]).coeff 2 = a2 := by
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

open Polynomial in
theorem quartic_coeff_three (a3 a2 a1 a0 : ℝ) :
    (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : ℝ[X]).coeff 3 = a3 := by
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

/-- The Routh–Hurwitz expression `a₃ a₂ a₁ - (a₁² + a₃² a₀)` in terms of the matrix entries. -/
noncomputable def RH4 (m00 m01 m02 m03 m10 m11 m12 m13 m21 m22 m31 m33 : ℝ) : ℝ :=
  (-m00 - m11 - m22 - m33) * (m00*m11 + m00*m22 + m00*m33 - m01*m10 + m11*m22 + m11*m33 - m12*m21 - m13*m31 + m22*m33)
      * (-m00*m11*m22 - m00*m11*m33 + m00*m12*m21 + m00*m13*m31 - m00*m22*m33 + m01*m10*m22
      + m01*m10*m33 - m02*m10*m21 - m03*m10*m31 - m11*m22*m33 + m12*m21*m33 + m13*m22*m31)
    - ((-m00*m11*m22 - m00*m11*m33 + m00*m12*m21 + m00*m13*m31 - m00*m22*m33 + m01*m10*m22
      + m01*m10*m33 - m02*m10*m21 - m03*m10*m31 - m11*m22*m33 + m12*m21*m33 + m13*m22*m31) ^ 2
      + (-m00 - m11 - m22 - m33) ^ 2 * (m00*m11*m22*m33 - m00*m12*m21*m33 - m00*m13*m22*m31 - m01*m10*m22*m33
      + m02*m10*m21*m33 + m03*m10*m22*m31))

/-- `routhHurwitz` as an explicit polynomial in the coordinates of `P`. -/
theorem routhHurwitz_eq (P : State) :
    routhHurwitz P = RH4 (1 - I P - 2 * U P - V P - E P) (-U P) (-U P) (-U P) (V P)
      (-γ * E P - δ_I) (-γ * I P) (U P) c (-δ_E) (α * δ_I) (-δ_V) := by
  unfold routhHurwitz jacobian
  rw [charpoly_sparse]
  simp only [quartic_coeff_zero, quartic_coeff_one, quartic_coeff_two, quartic_coeff_three]
  rfl


end AGlob
/- Routh–Hurwitz polynomial and normalization from the part (a) formalization by rdrd111. -/
namespace AGlob
set_option maxHeartbeats 6000000

noncomputable def e3 (q : ℝ) := dd+q+ee+ff
noncomputable def e2 (p q : ℝ) := (dd+q)*(ee+ff)+ee*ff+q*ee-gg*p*ff
noncomputable def e1 (p q : ℝ) := ee*ff*(dd+q+q-gg*p)
noncomputable def ca (p q : ℝ) := p+e3 q
noncomputable def cb (p q : ℝ) := e2 p q+p*e3 q+q*(dd+q)*kk
noncomputable def cc (p q : ℝ) :=
  e1 p q+p*e2 p q+q*(dd+q)*(kk*(ee+ff)+ee+mm*ff)
noncomputable def cd (p q : ℝ) := p*e1 p q+q*(dd+q)*ee*ff*(kk+1+mm)
noncomputable def rh (p q : ℝ) :=
  ca p q * cb p q * cc p q - (cc p q ^ 2 + ca p q ^ 2 * cd p q)
end AGlob
namespace AGlob
set_option maxHeartbeats 6000000

noncomputable def ba (u v l : ℝ) := u+dd*l+v+ee*l+ff*l
noncomputable def bb (u v l : ℝ) :=
  (dd*l+v)*(ee*l+ff*l)+(ee*l)*(ff*l)+v*(ee*l)-gg*u*(ff*l)+
  u*(dd*l+v+ee*l+ff*l)+v*(dd*l+v)*kk
noncomputable def bc (u v l : ℝ) :=
  (ee*l)*(ff*l)*(dd*l+v+v-gg*u)+
  u*((dd*l+v)*(ee*l+ff*l)+(ee*l)*(ff*l)+v*(ee*l)-gg*u*(ff*l))+
  v*(dd*l+v)*(kk*(ee*l+ff*l)+ee*l+mm*(ff*l))
noncomputable def bd (u v l : ℝ) :=
  u*(ee*l)*(ff*l)*(dd*l+v+v-gg*u)+v*(dd*l+v)*(ee*l)*(ff*l)*(kk+1+mm)
noncomputable def bRH (u v l : ℝ) :=
  ba u v l * bb u v l * bc u v l - (bc u v l ^ 2 + ba u v l ^ 2 * bd u v l)

theorem bRH_scale {u v l p q : ℝ} (hu : l*p = u) (hv : l*q = v) :
    bRH u v l = l^6 * rh p q := by
  subst u v
  have ha : ba (l*p) (l*q) l = l*ca p q := by unfold ba ca e3; ring
  have hb : bb (l*p) (l*q) l = l^2*cb p q := by unfold bb cb e2 e3; ring
  have hc : bc (l*p) (l*q) l = l^3*cc p q := by unfold bc cc e1 e2; ring
  have hd : bd (l*p) (l*q) l = l^4*cd p q := by unfold bd cd e1; ring
  unfold bRH rh
  rw [ha,hb,hc,hd]
  ring

noncomputable def yp (y : ℝ) := dd*mm*(1+y)+dd*(1+kk)+1
noncomputable def yq (y : ℝ) := gg*(1+y)-dd
noncomputable def yl (y : ℝ) := gg*mm*(1+y)^2+gg*(1+kk)*(1+y)+1
noncomputable def yb (b : ℝ) := b⁻¹-1
noncomputable def yRH (y : ℝ) := bRH (yp y) (yq y) (yl y)
theorem yRH_id {b : ℝ} (hb : 0 < b) :
    yRH (yb b) = (lw b/b^2)^6 * rh (pw b) (qw b) := by
  have hl : yl (yb b) = lw b/b^2 := by
    unfold yl yb lw
    field_simp
    ring
  have hw := (lw_pos hb.le).ne'
  unfold yRH
  rw [hl]
  apply bRH_scale
  · unfold pw yp yb cw
    field_simp
    ring
  · unfold qw yq yb
    field_simp
    ring
end AGlob
namespace AGlob
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable def yaPoly (y : ℝ) :=
  (1348401259440613159687578893347910077/7475129063557810000000000000000000) +
  (627083785599121142660192206347910077/3737564531778905000000000000000000)*y +
  (1257035512797054170744186847910077/7475129063557810000000000000000000)*y^2
theorem ba_id (y : ℝ) : ba (yp y) (yq y) (yl y) = yaPoly y := by
  unfold ba yaPoly yp yq yl mm kk gg dd ee ff
  ring
noncomputable def ybPoly (y : ℝ) :=
  (48293284863909932733216614334937698813201394630477293883882981651067843/13969388629211665363643802999025000000000000000000000000000000000000) +
  (653144273169796791184088880707484455722704458513349356654362106005727403/55877554516846661454575211996100000000000000000000000000000000000000)*y +
  (440145622773606605750359774149699410217533257340485376617413661646053977/55877554516846661454575211996100000000000000000000000000000000000000)*y^2 +
  (854795326854174691842904190110919955141530389104593735053799192011233/55877554516846661454575211996100000000000000000000000000000000000000)*y^3 +
  (409786361845098080512233296387536826234981520973236470316947413287/55877554516846661454575211996100000000000000000000000000000000000000)*y^4
theorem bb_id (y : ℝ) : bb (yp y) (yq y) (yl y) = ybPoly y := by
  unfold bb ybPoly yp yq yl mm kk gg dd ee ff
  ring
noncomputable def ycPoly (y : ℝ) :=
  (2070531217505202729268716747337497779692532620399355785171710814596853749708176335984725554876851/56297644910863682241525100950542830794860000000000000000000000000000000000000000000000000000) +
  (124038717488346766071322238384191808716572206779369102806080486101821793578609297955314566349700908741/562976449108636822415251009505428307948600000000000000000000000000000000000000000000000000000000)*y +
  (32823639639596471498030563016196973048104144528578650122228035901573394538989595459023113489486888741/112595289821727364483050201901085661589720000000000000000000000000000000000000000000000000000000)*y^2 +
  (365871733158478637072609183454459766305347677232450087320852021537060274904868489084248758665287573/3311626171227275425972064761796637105580000000000000000000000000000000000000000000000000000000)*y^3 +
  (17066322031041524984992880202948063079652215391838219136147569288928022310377025275066750017143741/56297644910863682241525100950542830794860000000000000000000000000000000000000000000000000000000)*y^4 +
  (30599994569073877690519041942924405182256892432113975989378038218491679990485851487882978100741/112595289821727364483050201901085661589720000000000000000000000000000000000000000000000000000000)*y^5 +
  (44319391426998061407874234270829037945584497363710616042128659643203382621180804241315908741/562976449108636822415251009505428307948600000000000000000000000000000000000000000000000000000000)*y^6
theorem bc_id (y : ℝ) : bc (yp y) (yq y) (yl y) = ycPoly y := by
  unfold bc ycPoly yp yq yl mm kk gg dd ee ff
  ring
noncomputable def ydPoly (y : ℝ) :=
  (16596441105152168295894371865361709429871498855904819802743928171329114234123412247890828937827900300609432646647014259090794881759/16833286467322181794502005526022270266486866938474434264000000000000000000000000000000000000000000000000000000000000000000000) +
  (374596359050655973919243549794994910052338708591238006207468406070839697167656306035322776828671148713473190160181438905761131766787/84166432336610908972510027630111351332434334692372171320000000000000000000000000000000000000000000000000000000000000000000000)*y +
  (584149804211526958788675087016804525654411130537087892588970751934902794657972495387053184846125451993898938355284680017550361566027/84166432336610908972510027630111351332434334692372171320000000000000000000000000000000000000000000000000000000000000000000000)*y^2 +
  (76380987091756709167380521231590850658270985808593714193566860853777872394385372128093786018317500639448058317205615226730287127231/16833286467322181794502005526022270266486866938474434264000000000000000000000000000000000000000000000000000000000000000000000)*y^3 +
  (17892235611768449319032216279180560286089793857995165197853410449698487395407405523339806823334648041524371862213399551687131582453/16833286467322181794502005526022270266486866938474434264000000000000000000000000000000000000000000000000000000000000000000000)*y^4 +
  (10672159731197170893501056643790260307768362657995719030237248543196451645935689101224154893679938038826542866520010680738466521/3366657293464436358900401105204454053297373387694886852800000000000000000000000000000000000000000000000000000000000000000000)*y^5 +
  (264808122304140246071051881792238447226131705897439202620033592791734574570980988243694747309284526222106257046071972854042897/84166432336610908972510027630111351332434334692372171320000000000000000000000000000000000000000000000000000000000000000000000)*y^6 +
  (86967606969291434202948739953803536693575887422114988939509667192726893029664298702359852627410037687971279836981818864017/84166432336610908972510027630111351332434334692372171320000000000000000000000000000000000000000000000000000000000000000000000)*y^7
theorem bd_id (y : ℝ) : bd (yp y) (yq y) (yl y) = ydPoly y := by
  unfold bd ydPoly yp yq yl mm kk gg dd ee ff
  ring
noncomputable def yPoly (y : ℝ) :=
  (-246871474248618154144057956147482949083533738078738886782818470581290695364960397713301572845617491348275778364172817608261757677842153489442823158316611651810496744942746139916731432444524057127799720731/23515072056887309014101318827150489256552659598423111431649780473647515876945341859260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
  (915476822039433807094166551618252606419997524202902408447112830536931141262980312766211333998378882028640085563385894602818258311722126734312499815760016182447238270361385960987769730213043524345857497396051/58787680142218272535253297067876223141381648996057778579124451184118789692363354648150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y +
  (8980463507431337185792506008675296750344923607645097095417696029471435268436802448044792937911373055858222224598781036571228595683857719407093814218170644870144283828230569833498151313658195226200267824081083/29393840071109136267626648533938111570690824498028889289562225592059394846181677324075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^2 +
  (9603177190990485316918737188204748615377230298869768077534688164839679146845319732204895257609717196109292756731973075484552900350584832466488324459260904808042870659795555288168456196818671995193672126220271/11757536028443654507050659413575244628276329799211555715824890236823757938472670929630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^3 +
  (1376671717826242144627564528743053515085105647998319934940946372816296444001177623065569007101712978899103921973560113024614852242436590398108921999964707875640424731045060191906146288595841141495476840314391/1469692003555456813381332426696905578534541224901444464478111279602969742309083866203750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^4 +
  (2966702314971099220062898208149610886647875922420481634375467061076266658339305888427185657097636729561624863847799606624862109174988588907329825766195306151684629293144430151822823146850359508786071277233943/5878768014221827253525329706787622314138164899605777857912445118411878969236335464815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^5 +
  (1556078915861936922030479071730029258070092498313616427382430222673206589442812883669291288680181439993701204682848224130073437190120439083901552542886817081408195204942071699533539777506178363831063459575653/14696920035554568133813324266969055785345412249014444644781112796029697423090838662037500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^6 +
  (18144274420035822675697144965067936321935776547739270296517960041865224443719135131163945791971151803283316352550767595123136405939329860149443212892816846501779646651960694924512814656055754415305044331511/29393840071109136267626648533938111570690824498028889289562225592059394846181677324075000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^7 +
  (261343891154223172746805854917497045214155982224973608334159466064248516002120860687198191286804955790367117530645149116664186547071329506225549420073108542382031097011294420403268925686175779761677607/172904941594759625103686167846694773945240144106052289938601327012114087330480454847500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^8 +
  (23196211380895826745297854234315626933365127369972456414543722853911760831397000917446894470932083328433787280750930906393778786258524573711057266097693137792471684372374373238930923892269655665574203/11757536028443654507050659413575244628276329799211555715824890236823757938472670929630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^9 +
  (8494461469005626987347376549431096285134963439880764667085032189446317177338399979937449298977729108150023860828696820373253570170343470771483058698374314635023046546138188252654225598331637014503/5878768014221827253525329706787622314138164899605777857912445118411878969236335464815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^10 +
  (33069714079826935443630082988650161921752908334583628097549263624046391376688959567564294281505062020821293585886587029909302594449650051850595997659385870174261663019622204346436954032427375111/58787680142218272535253297067876223141381648996057778579124451184118789692363354648150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^11 +
  (667884782942646505720253170697252727847698006193039597823302208923602281408643638320129646012781355952436143250849371071806069658830192763884317906214724792036673741869545126854381575875207/7348460017777284066906662133484527892672706124507222322390556398014848711545419331018750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*y^12
theorem y_id (y : ℝ) : yRH y = yPoly y := by
  unfold yRH bRH
  rw [ba_id,bb_id,bc_id,bd_id]
  unfold yPoly yaPoly ybPoly ycPoly ydPoly
  ring
theorem y_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : yRH x < yRH y := by
  rw [y_id,y_id]
  unfold yPoly
  linarith only [h,pow_le_pow_left₀ hx h.le 2,
    pow_le_pow_left₀ hx h.le 3,
    pow_le_pow_left₀ hx h.le 4,
    pow_le_pow_left₀ hx h.le 5,
    pow_le_pow_left₀ hx h.le 6,
    pow_le_pow_left₀ hx h.le 7,
    pow_le_pow_left₀ hx h.le 8,
    pow_le_pow_left₀ hx h.le 9,
    pow_le_pow_left₀ hx h.le 10,
    pow_le_pow_left₀ hx h.le 11,
    pow_le_pow_left₀ hx h.le 12]

noncomputable def blo : ℝ := 878642310083113715888022/1000000000000000000000000
noncomputable def bhi : ℝ := 878642310083113715888023/1000000000000000000000000
theorem ylo_sign : 0 < yRH (yb blo) := by
  rw [y_id]
  norm_num [yb,blo,yPoly]
theorem yhi_sign : yRH (yb bhi) < 0 := by
  rw [y_id]
  norm_num [yb,bhi,yPoly]
end AGlob
/- Equilibrium and threshold calculations adapted from the part (a) formalization by rdrd111. -/
namespace AGlob
set_option maxHeartbeats 1500000

theorem lw_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : lw a ≤ lw b :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (mul_pos gg_pos (add_pos zero_lt_one kk_pos)).le)) (mul_le_mul h h ha (ha.trans h))
theorem nw_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    nw b < nw a := by
  have hp := mul_pos ff_pos mm_pos
  have ha1 := hab.trans_le hb
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hab.le dd_pos.le) gg)
      hp.le) (sub_nonneg.mpr hb)
  have he := mul_pos hp (gd_pos ha1.le)
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) he
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) (lw_pos (ha.trans hab.le)))
    (div_le_div_of_nonneg_left (mul_pos he (sub_pos.mpr ha1)).le (lw_pos ha) (lw_mono ha hab.le))
theorem nw_zero : nw 0 = ff := by
  have hm := mm_pos.ne'
  have hg := gg_pos.ne'
  simp [nw,lw]
  field_simp
theorem nw_one : nw 1 = 0 := by simp [nw]
theorem nw_lt {b : ℝ} (hb : 0 < b) (h : b ≤ 1) : nw b < ff :=
  (nw_anti le_rfl hb h).trans_eq nw_zero
theorem yb_nn {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : 0 ≤ yb b := by
  unfold yb
  apply sub_nonneg.mpr
  simpa using (inv_le_inv₀ zero_lt_one hb).mpr hb'
theorem yb_anti {a b : ℝ} (ha : 0 < a) (hab : a < b) : yb b < yb a :=
  sub_lt_sub_right ((inv_lt_inv₀ (ha.trans hab) ha).mpr hab) _
theorem y_zero {b : ℝ} (hb : 0 < b) :
    yRH (yb b) = 0 ↔ rh (pw b) (qw b) = 0 := by
  rw [yRH_id hb, mul_eq_zero]
  have h : (lw b/b^2)^6 ≠ 0 := pow_ne_zero 6 (div_ne_zero (lw_pos hb.le).ne' (pow_ne_zero 2 hb.ne'))
  exact or_iff_right h
theorem rh_order {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (he : rh (pw a) (qw a) = 0) : rh (pw b) (qw b) ≠ 0 := by
  have h := y_lt (yb_nn (ha.trans hab) hb) (yb_anti ha hab)
  rw [(y_zero ha).mpr he] at h
  exact fun e => h.ne ((y_zero (ha.trans hab)).mpr e)
theorem n0_box {B : ℝ} (h : blo ≤ B) (k : B ≤ bhi) :
    819194611143281390411/1000000000000000000000000 < nw B ∧
    nw B < 819194611143281390412/1000000000000000000000000 := by
  have a : 0 < blo := by norm_num [blo]
  have b : bhi ≤ 1 := by norm_num [bhi]
  have f {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : nw y ≤ nw x := by
    rcases hxy.eq_or_lt with rfl|hs
    · exact le_rfl
    · exact (nw_anti hx hs hy).le
  constructor
  · apply lt_of_lt_of_le _ (f (a.le.trans h) k b)
    norm_num [nw,bhi,lw,mm,kk,gg,ff,dd,ee]
  · apply lt_of_le_of_lt (f a.le h (k.trans b))
    norm_num [nw,blo,lw,mm,kk,gg,ff,dd,ee]
end AGlob
namespace AGlob
set_option maxHeartbeats 3000000
open Set

theorem y_cont : Continuous yRH := by
  have E : yRH = yPoly := funext y_id
  rw [E]
  unfold yPoly
  fun_prop

theorem nw_cover {N : ℝ} (hN : 0 < N) (hn : N < ff) :
    ∃ b, 0 < b ∧ b < 1 ∧ nw b = N := by
  have hc : ContinuousOn nw (Icc 0 1) := by
    change ContinuousOn ((fun b => ff*mm*(gg-dd*b)*(1-b)) / lw) (Icc 0 1)
    apply ContinuousOn.div
    · fun_prop
    · unfold lw
      fun_prop
    · exact fun b h => (lw_pos h.1).ne'
  obtain ⟨b,hb,h⟩ := intermediate_value_Icc' zero_le_one hc
    (show N ∈ Icc (nw 1) (nw 0) by rw [nw_one,nw_zero]; exact ⟨hN.le,hn.le⟩)
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2 ?_,h⟩
  · intro e
    rw [← e,nw_zero] at h
    exact hn.ne h.symm
  · intro e
    rw [e,nw_one] at h
    exact hN.ne h

theorem nw_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : nw b ≥ nw a) : b ≤ a :=
  le_of_not_gt (fun e => (nw_anti ha e hb).not_ge h)
end AGlob
namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 1500000

theorem flow_unique {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (hx : 0 < x 0) (hy : 0 < x 1) (he : flow b x = 0) : x = unit4 := by
  have g : x 0 * gain b x = 0 := congrFun he 0
  have i : fy b x = 0 := congrFun he 1
  have j : ee*(x 1-x 2) = 0 := congrFun he 2
  have k : ff*(x 1-x 3) = 0 := congrFun he 3
  have e := (mul_eq_zero.mp g).resolve_left hx.ne'
  have r := (sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left ee_pos.ne')).symm
  have s := (sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left ff_pos.ne')).symm
  unfold gain ell kon at e
  unfold fy at i
  rw [r,s] at e i
  have hd := add_pos dd_pos (qw_pos hb hu.le)
  have f := sub_pos.mpr hu
  have hq := qw_pos hb hu.le
  have a : 0 < (dd+qw b)*(1-b+b*x 1)*qw b*(1+kk+mm)+
      pw b*((dd+qw b)*(1-b)+qw b*x 1) :=
    add_pos (mul_pos (mul_pos (mul_pos hd (add_pos f (mul_pos hb hy))) hq)
      (add_pos (add_pos zero_lt_one kk_pos) mm_pos))
      (mul_pos (pw_pos hb) (add_pos (mul_pos hd f) (mul_pos hq hy)))
  have y : x 1 = 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((dd+qw b)*(1-b+b*x 1)*qw b*(1+kk+mm)+
        pw b*((dd+qw b)*(1-b)+qw b*x 1))*(x 1-1) = 0 by
      linear_combination -((dd+qw b)*(1-b+b*x 1))*e - pw b*i)).resolve_left a.ne'
  have z : x 0 = 1 := by
    rw [y] at e
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show pw b*(x 0-1) = 0 by linear_combination -e)).resolve_left
      (pw_pos hb).ne'
  funext l
  fin_cases l
  · exact z
  · exact y
  · exact r.trans y
  · exact s.trans y

theorem eq_unique {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {P : Pt} (he : IsPosEquilibrium (nw b) P) : P = eq4 b := by
  have hp := physical_norm hb hu.le P
  have k : flow b (normX b P) = 0 := by
    funext j
    have e := scale_field hb (normX b P) j
    rw [hp,he.2] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (scale_pos hb hu.le j).ne'
  have a : 0 < normX b P 0 :=
    div_pos (sub_pos.mpr (he.1 0)) (scale_pos hb hu.le 0)
  have d : 0 < normX b P 1 :=
    div_pos (sub_pos.mpr (he.1 1)) (scale_pos hb hu.le 1)
  rw [flow_unique hb hu a d k] at hp
  exact hp.symm
end AGlob
namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 3000000

theorem same_hur {a b f d u v z r : ℝ} (h : a = u) (k : b = v) (l : f = z) (m : d = r) :
    a*b*f-(f^2+a^2*d) = u*v*z-(z^2+u^2*r) := by rw [h,k,l,m]
theorem rh_transfer {p q v : ℝ} (h : p*v = kk*q*(dd+q)) :
    RH4 (-p) (-p) (-p) (-p) v (-(dd+q)) (-(kk*q)) p c (-ee) (ff*gg) (-ff) =
      rh p q := by
  unfold RH4 rh
  apply same_hur
  · unfold ca e3; ring
  · unfold cb e3 e2
    linear_combination h + q*ck
  · unfold cc e2 e1 mm
    linear_combination (ee+ff+c+ff*gg)*h + (p*q+q*ff+q*(dd+q))*ck
  · unfold cd e1 mm
    linear_combination (ee*ff+c*ff+ee*ff*gg)*h + (p*q*ff+q*(dd+q)*ff)*ck

theorem eq_rh {b : ℝ} (hb : 0 < b) : routhHurwitz (eq4 b) = rh (pw b) (qw b) := by
  have a : U (eq4 b) = pw b := by simp [U,eq4,physical,scaleX,unit4,offsetX]
  have i : I (eq4 b) = kk*qw b := by simp [I,eq4,physical,scaleX,unit4,offsetX]
  have e : E (eq4 b) = qw b := by simp [E,eq4,physical,scaleX,unit4,offsetX]
  have v : V (eq4 b) = mm*qw b + nw b/ff := by simp [V,eq4,physical,scaleX,unit4,offsetX]
  have hv : pw b * V (eq4 b) = kk*qw b*(dd+qw b) := by
    rw [v,mul_add,pmq hb,pshift hb]
    ring
  have j : 1-I (eq4 b)-2*U (eq4 b)-V (eq4 b)-E (eq4 b) = -pw b := by
    rw [a,i,v,e]
    have k := ell_n hb.le
    unfold ell at k
    linarith only [k]
  rw [routhHurwitz_eq,j,a,i,e,ak]
  have d0 : -γ*qw b-δ_I = -(dd+qw b) := by change -1*qw b-dd = _; ring
  have d1 : -γ*(kk*qw b) = -(kk*qw b) := by rw [γ,neg_one_mul]
  rw [d0,d1]
  exact rh_transfer hv

theorem threshold_of_root {B : ℝ} (bp : 0 < B) (bu : B < 1)
    (he : rh (pw B) (qw B) = 0) : IsHopfThreshold (nw B) := by
  refine ⟨nw_pos bp.le bu,nw_lt bp bu.le,⟨_,eq_pos bp bu,(eq_rh bp).trans he⟩,?_⟩
  intro N hn hN P hp
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hN.trans (nw_lt bp bu.le))
  have hl : B < b := not_le.mp (fun hle => by
    rcases hle.eq_or_lt with h'|h'
    · exact hN.ne (congrArg nw h')
    · exact (nw_anti hb.le h' bu.le).not_ge hN.le)
  rw [eq_unique hb hu hp,eq_rh hb]
  exact rh_order bp hl hu.le he

theorem cutoff : ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
    0.000819194611143281390411 < N₀ ∧ N₀ < 0.000819194611143281390412 := by
  have ha : 0 < blo := by norm_num [blo]
  have e : blo ≤ bhi := by norm_num [blo,bhi]
  have hy : ContinuousOn yb (Set.Icc blo bhi) :=
    (continuousOn_id.inv₀ (fun _ hx => (lt_of_lt_of_le ha hx.1).ne')).sub continuousOn_const
  have ht : ContinuousOn (fun b => yRH (yb b)) (Set.Icc blo bhi) := y_cont.comp_continuousOn hy
  obtain ⟨B,hB,hz⟩ := intermediate_value_Icc' e ht
    (show (0:ℝ) ∈ Set.Icc (yRH (yb bhi)) (yRH (yb blo)) from ⟨yhi_sign.le,ylo_sign.le⟩)
  have bp := ha.trans_le hB.1
  have bu := hB.2.trans_lt (show bhi < 1 by norm_num [bhi])
  have he := (y_zero bp).mp hz
  obtain ⟨l,u⟩ := n0_box hB.1 hB.2
  exact ⟨nw B,threshold_of_root bp bu he,by linarith only [l],by linarith only [u]⟩

theorem threshold_unique {M N : ℝ} (h : IsHopfThreshold M) (k : IsHopfThreshold N) : M = N := by
  obtain ⟨P,hP,hp⟩ := h.2.2.1
  obtain ⟨Q,hQ,hq⟩ := k.2.2.1
  exact le_antisymm (le_of_not_gt (fun e => h.2.2.2 N k.1 e Q hQ hq))
    (le_of_not_gt (fun e => k.2.2.2 M h.1 e P hP hp))

theorem overlap : 0.00081641545 < nw 0.87899 ∧ nw 0.87899 < 0.00081641546 := by
  norm_num [nw,lw,mm,kk,gg,ff,dd,ee]

theorem wide_parameters {N : ℝ} (hn : 0 < N) (hi : N ≤ nw 0.87899) :
    ∃ b ∈ Set.Ico (0.87899:ℝ) 1, nw b = N := by
  obtain ⟨b,p,u,rfl⟩ := nw_cover hn (hi.trans_lt (nw_lt (by norm_num) (by norm_num)))
  exact ⟨b,⟨nw_comparison p.le (by norm_num) hi,u⟩,rfl⟩
end AGlob
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A linear bound that is preserved by sufficiently small forward
    Euler steps. The constants are independent of the number of steps. -/
def load4 (x : Pt) : ℝ := x 0 + kk*x 1 + kk*x 2 + kk/10*x 3

def boundedRegion (M : ℝ) : Set Pt := {x | (∀ i, 0 ≤ x i) ∧ load4 x ≤ M}

theorem load_cont : Continuous load4 := by unfold load4; fun_prop

theorem bounded_compact (M : ℝ) : IsCompact (boundedRegion M) := by
  have closed : IsClosed (boundedRegion M) :=
    (isClosed_Ici (a:=(0:Pt))).inter (isClosed_le load_cont continuous_const)
  apply (isCompact_Icc (a:=(0:Pt)) (b:=fun _ => M/(kk/10))).of_isClosed_subset closed
  rintro x ⟨pos,bd⟩
  refine ⟨pos,?_⟩
  intro i
  have hp := kk_pos
  have sm : kk < 1 := by norm_num [kk,ee]
  apply (le_div_iff₀ (by positivity : 0 < kk/10)).mpr
  unfold load4 at bd
  have h0 := mul_le_of_le_one_left (pos 0) sm.le
  have h1 := mul_nonneg hp.le (pos 1)
  have h2 := mul_nonneg hp.le (pos 2)
  have h3 := mul_nonneg hp.le (pos 3)
  fin_cases i
  · change x 0 * (kk/10) ≤ M; linarith only [pos 0,h0,h1,h2,h3,bd]
  · change x 1 * (kk/10) ≤ M; linarith only [pos 0,h1,h2,h3,bd]
  · change x 2 * (kk/10) ≤ M; linarith only [pos 0,h1,h2,h3,bd]
  · change x 3 * (kk/10) ≤ M; linarith only [pos 0,h1,h2,h3,bd]

theorem load_control {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (pos : ∀ i, 0 ≤ x i) : load4 (rhs b x) ≤ 2 - load4 x := by
  have k := kk_pos
  have q : 0 ≤ shiftQ b := mul_nonneg (sub_nonneg.mpr hu.le)
    (div_nonneg (qw_pos hb hu.le).le hb.le)
  have s : mm * shiftQ b ≤ 1 := by
    have e : nw b/ff = mm * shiftQ b := by rw [n_shift hb,shiftQ]; field_simp
    rw [← e,div_le_iff₀ ff_pos,one_mul]
    exact (nw_lt hb hu.le).le
  have gain : x 0 * (1-x 0-kon x) ≤ x 0 * (1-x 0-mm*x 3) := by
    apply mul_le_mul_of_nonneg_left _ (pos 0)
    unfold kon
    linarith only [mul_nonneg k.le (pos 1),pos 2]
  have drop : -(dd+x 2)*x 1 ≤ -dd*x 1 := by
    linarith only [mul_nonneg (pos 2) (pos 1)]
  have c1 : kk*(-dd+ee+ff/10+1) ≤ 0 := by norm_num [kk,dd,ee,ff]
  have c2 : kk*(1-ee) ≤ 0 := by norm_num [kk,ee]
  have c3 : kk/10*(1-ff) ≤ 0 := by norm_num [kk,ee,ff]
  have c4 : kk/10*ff*shiftQ b ≤ 1 := by
    apply le_trans _ s
    apply mul_le_mul_of_nonneg_right _ q
    norm_num [mm,gg,kk,dd,ee,ff]
  simp only [load4,rhs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  unfold mm at gain
  linarith only [gain,mul_le_mul_of_nonneg_left drop k.le,
    mul_nonpos_of_nonpos_of_nonneg c1 (pos 1),
    mul_nonpos_of_nonpos_of_nonneg c2 (pos 2),
    mul_nonpos_of_nonpos_of_nonneg c3 (pos 3),c4,sq_nonneg (x 0-1)]

theorem loss_nonneg {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (pos : ∀ i, 0 ≤ x i) (i : Fin 4) : 0 ≤ rhs b x i + loss x i * x i := by
  have shift := mul_nonneg (sub_nonneg.mpr hu.le) (div_nonneg (qw_pos hb hu.le).le hb.le)
  change 0 ≤ shiftQ b at shift
  fin_cases i <;> simp [rhs,loss]
  · linarith
  · exact mul_nonneg (mul_nonneg gg_pos.le (pos 3)) (pos 0)
  · linarith only [mul_nonneg ee_pos.le (pos 1)]
  · linarith only [mul_nonneg ff_pos.le (pos 1),mul_nonneg ff_pos.le shift]

theorem step_invariant {b M : ℝ} (hb : 0 < b) (hu : b < 1) (hm : 2 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Icc (0:ℝ) δ, ∀ x ∈ boundedRegion M,
      x + h • rhs b x ∈ boundedRegion M := by
  have cl : Continuous loss := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [loss,kon] <;> fun_prop
  obtain ⟨C,hC⟩ := (bounded_compact M).bddAbove_image cl.norm.continuousOn
  let L := max 1 C
  have L1 : 1 ≤ L := le_max_left _ _
  have lp : 0 < L := zero_lt_one.trans_le L1
  refine ⟨1/L,by positivity,?_⟩
  intro h hh x hx
  have small := (le_div_iff₀ lp).mp hh.2
  have one : h ≤ 1 := (le_mul_of_one_le_right hh.1 L1).trans small
  refine ⟨?_,?_⟩
  · intro i
    have li : loss x i ≤ L := (le_abs_self _).trans ((coord_le (loss x) i).trans
      ((hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)))
    have m := (mul_le_mul_of_nonneg_left li hh.1).trans small
    change 0 ≤ x i + h * rhs b x i
    linarith only [mul_nonneg hh.1 (loss_nonneg hb hu hx.1 i),
      mul_nonneg (sub_nonneg.mpr m) (hx.1 i)]
  · have eq : load4 (x + h • rhs b x) = load4 x + h * load4 (rhs b x) := by
      simp only [load4,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (load_control hb hu hx.1) hh.1,
      mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr hx.2),
      mul_nonneg hh.1 (sub_nonneg.mpr hm)]
end
end AGlob.Entry
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Euler

def path (F : Pt → Pt) (x : Pt) (h : ℝ) : ℕ → Pt
  | 0 => x
  | k+1 => path F x h k + h • F (path F x h k)

variable {F : Pt → Pt} {x w : Pt} {h C : ℝ} {i j : ℕ}

theorem forward (hp : 0 ≤ h) (ij : i ≤ j)
    (bound : ∀ k ∈ Icc i j, ‖F (path F x h k) - w‖ ≤ C) :
    ‖path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w‖ ≤ C * ((j:ℝ)*h-i*h) := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have prev := ih (fun k m => bound k ⟨m.1,m.2.trans (Nat.le_succ j)⟩)
    have extra : ‖h • (F (path F x h j)-w)‖ ≤ h*C := by
      rw [norm_smul,Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (bound j ⟨ij,Nat.le_succ j⟩) hp
    have e : path F x h (j+1) - path F x h i - (((j+1:ℕ):ℝ)*h-i*h) • w =
        (path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w) + h • (F (path F x h j)-w) := by
      rw [path,Nat.cast_succ,add_mul,one_mul,add_sub_right_comm ((j:ℝ)*h),add_smul,smul_sub]
      abel
    rw [e,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add prev extra).trans (by ring_nf; exact le_rfl))

theorem increment (hp : 0 ≤ h)
    (bound : ∀ k ∈ uIcc i j, ‖F (path F x h k) - w‖ ≤ C) :
    ‖path F x h j - path F x h i - ((j:ℝ)*h-i*h) • w‖ ≤ C * |(j:ℝ)*h-i*h| := by
  rcases le_total i j with ij|ji
  · rw [uIcc_of_le ij] at bound
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ij) hp))]
    exact forward hp ij bound
  rw [uIcc_of_ge ji] at bound
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ji) hp)),← norm_neg,
    neg_sub,← neg_sub ((i:ℝ)*h) ((j:ℝ)*h),neg_smul,sub_eq_neg_add]
  have swap : - (path F x h j - path F x h i) + - (((i:ℝ)*h - j*h) • w) =
      path F x h i - path F x h j - (((i:ℝ)*h - j*h) • w) := by abel
  rw [swap]
  exact forward hp ji bound

theorem speed (hp : 0 ≤ h) (bound : ∀ k, ‖F (path F x h k)‖ ≤ C) (i j : ℕ) :
    dist (path F x h j) (path F x h i) ≤ C * |(j:ℝ)*h-i*h| := by
  rw [dist_eq_norm]
  simpa only [smul_zero,sub_zero] using increment (x:=x) (F:=F) (w:=0) (i:=i) (j:=j) hp
    (C:=C) (fun k _ => by simpa using bound k)

def size (δ : ℝ) (n : ℕ) := δ / (n+1:ℝ)
def index (δ t : ℝ) (n : ℕ) := ⌊t / size δ n⌋₊
def atGrid (δ t : ℝ) (n : ℕ) := (index δ t n : ℝ) * size δ n
def sample (F : Pt → Pt) (x : Pt) (δ t : ℝ) (n : ℕ) :=
  path F x (size δ n) (index δ t n)

variable {δ t : ℝ}

theorem size_mem (d : 0 < δ) (n : ℕ) : size δ n ∈ Ioc (0:ℝ) δ := by
  unfold size
  exact ⟨by positivity,div_le_self d.le (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩

theorem time_close (d : 0 < δ) (ht : 0 ≤ t) : Tendsto (atGrid δ t) atTop (𝓝 t) := by
  have sm : Tendsto (size δ) atTop (𝓝 0) := by
    unfold size
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ
  have sl : Tendsto (fun n => t - size δ n) atTop (𝓝 t) := by
    simpa only [sub_zero] using sm.const_sub t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le sl tendsto_const_nhds
  · intro n
    have hp := (size_mem d n).1
    have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t/size δ n))
    unfold atGrid index
    linarith
  intro n
  have hp := (size_mem d n).1
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le))

end Euler
end
end AGlob.Entry
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Euler
variable {F : Pt → Pt} {δ : ℝ} {x : Pt} {K : Set Pt}

/-- A common ultrafilter gives a limit for every time, including zero.
    Compactness is needed only in state space. -/
theorem simult (compact : IsCompact K) (mem : ∀ n k, path F x (size δ n) k ∈ K) :
    ∃ (l : Filter ℕ) (y : ℝ → Pt), l.NeBot ∧ l ≤ atTop ∧ y 0 = x ∧
      ∀ t, y t ∈ K ∧ Tendsto (sample F x δ t) l (𝓝 (y t)) := by
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have limits (t : ℝ) : ∃ z, z ∈ K ∧ Tendsto (sample F x δ t) f (𝓝 z) := by
    have late : ∀ᶠ n in (f : Filter ℕ), sample F x δ t n ∈ K :=
      Eventually.of_forall (fun n => mem n (index δ t n))
    obtain ⟨z,hz,h⟩ := compact.ultrafilter_le_nhds (f.map (sample F x δ t))
      (by rw [Ultrafilter.coe_map,le_principal_iff]; exact late)
    exact ⟨z,hz,h⟩
  choose y hy using limits
  have zero : Tendsto (sample F x δ 0) f (𝓝 x) := by
    have e : sample F x δ 0 = fun _ => x := by funext n; simp [sample,index,path]
    rw [e]; exact tendsto_const_nhds
  exact ⟨f,y,inferInstance,Ultrafilter.of_le _,tendsto_nhds_unique (hy 0).2 zero,hy⟩

theorem grid_dist {i j k : ℕ} {h : ℝ} (hp : 0 ≤ h) (m : k ∈ uIcc i j) :
    |(k:ℝ)*h-i*h| ≤ |(j:ℝ)*h-i*h| := by
  rw [← Real.dist_eq,← Real.dist_eq]
  have ord : Monotone (fun u : ℕ => (u:ℝ)*h) := fun _ _ e =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hp
  have mid : (k:ℝ)*h ∈ uIcc ((i:ℝ)*h) ((j:ℝ)*h) := by
    rcases mem_uIcc.mp m with u|u
    · exact mem_uIcc.mpr (Or.inl ⟨ord u.1,ord u.2⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨ord u.1,ord u.2⟩)
  simpa only [dist_comm ((i:ℝ)*h)] using
    Real.dist_le_of_mem_uIcc mid (left_mem_uIcc (a:=(i:ℝ)*h) (b:=(j:ℝ)*h))

theorem differentiate (d : 0 < δ) (cont : Continuous F)
    {C : ℝ} (cp : 0 < C) (bd : ∀ n k, ‖F (path F x (size δ n) k)‖ ≤ C)
    {l : Filter ℕ} [l.NeBot] (top : l ≤ atTop) {y : ℝ → Pt}
    (lim : ∀ t, Tendsto (sample F x δ t) l (𝓝 (y t))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (F (y t)) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hp
  obtain ⟨r,rp,close⟩ := Metric.continuousAt_iff.mp
    (cont.continuousAt (x:=y t)) ε hp
  have ball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t (r/2/C) :=
    Metric.ball_mem_nhds t (div_pos (half_pos rp) cp)
  filter_upwards [eventually_mem_nhdsWithin,ball.filter_mono nhdsWithin_le_nhds] with s hs near
  have sm : C*|s-t| < r/2 := by
    rw [mul_comm,← Real.dist_eq]
    exact (lt_div_iff₀ cp).mp near
  have dt := ((time_close d (show 0 ≤ s from hs)).sub (time_close d ht)).mono_left top
  have lim1 := (((lim s).sub (lim t)).sub (dt.smul_const (F (y t)))).norm
  have lim2 := dt.abs.const_mul ε
  rw [Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto lim1 lim2
  filter_upwards [(dt.abs.const_mul C).eventually (gt_mem_nhds sm),
    Metric.tendsto_nhds.mp (lim t) (r/2) (half_pos rp)] with n small ne
  have h := (size_mem d n).1.le
  apply increment (F:=F) (x:=x) (i:=index δ t n) (j:=index δ s n) h
  intro k hk
  rw [← dist_eq_norm]
  apply (close _).le
  apply (dist_triangle _ (sample F x δ t n) _).trans_lt
  have base := (speed h (bd n) (index δ t n) k).trans
    (mul_le_mul_of_nonneg_left (grid_dist h hk) cp.le)
  exact (add_lt_add (base.trans_lt small) ne).trans_eq (add_halves r)

/-- An invariant compact set for every sufficiently short Euler step
    supplies a global forward solution, by a compactness argument. -/
theorem exists_path (cont : Continuous F) (cap : IsCompact K) (init : x ∈ K)
    (d : 0 < δ) (step : ∀ h ∈ Icc (0:ℝ) δ, ∀ z ∈ K, z + h • F z ∈ K) :
    ∃ y : ℝ → Pt, y 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
      y t ∈ K ∧ HasDerivWithinAt y (F (y t)) (Ici 0) t := by
  have mem (n k : ℕ) : path F x (size δ n) k ∈ K := by
    induction k with
    | zero => exact init
    | succ k ih => exact step _ ⟨(size_mem d n).1.le,(size_mem d n).2⟩ _ ih
  obtain ⟨l,y,ne,top,first,hy⟩ := simult cap mem
  obtain ⟨A,hA⟩ := cap.bddAbove_image cont.norm.continuousOn
  have bp : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  have speed (n k : ℕ) : ‖F (path F x (size δ n) k)‖ ≤ max 1 A :=
    (hA ⟨_,mem n k,rfl⟩).trans (le_max_right _ _)
  exact ⟨y,first,fun t ht => ⟨(hy t).1,differentiate d cont bp speed top (fun u => (hy u).2) ht⟩⟩
end Euler

theorem forward_exists {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (pos : ∀ i, 0 ≤ x i) :
    ∃ y : ℝ → Pt, y 0 = x ∧ Ahead b y ∧
      ∀ t : ℝ, 0 ≤ t → y t ∈ boundedRegion (max 2 (load4 x)) := by
  let M := max 2 (load4 x)
  obtain ⟨δ,d,step⟩ := step_invariant hb hu (show 2 ≤ M from le_max_left _ _)
  have init : x ∈ boundedRegion M := ⟨pos,le_max_right _ _⟩
  have c : Continuous (rhs b) := rhs_continuous b
  obtain ⟨y,h,g⟩ := Euler.exists_path c (bounded_compact M) init d step
  exact ⟨y,h,fun t ht => (g t ht).2,fun t ht => (g t ht).1⟩
end
end AGlob.Entry
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem Ahead.unique {b : ℝ} {x y : ℝ → Pt} (dx : Ahead b x) (dy : Ahead b y)
    (init : x 0 = y 0) : EqOn x y (Ici 0) :=
  fun t ht => (dx.walk t).unique (dy.walk t) init (right_mem_Icc.mpr ht)

theorem restore_forward {b : ℝ} (bp : 0 < b) (hu : b < 1)
    {x : ℝ → Pt} (dx : Ahead b x) (pos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ x t i) :
    IsSolution (nw b) (fun t => restore (x t)) := by
  refine ⟨fun t ht i => mul_nonneg (factor_pos i).le (pos t ht i),?_⟩
  intro t ht
  rw [restore_field bp hu]
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact (hasDerivWithinAt_pi.mp (dx t ht) i).const_mul (factor i)

/-- Existence and uniqueness are on the forward half-line. The definition
    of IsSolution places no conditions on the negative-time extension. -/
theorem initial_value {N : ℝ} (hn : 0 < N) (hi : N < δ_V)
    {u : State} (pos : InNonnegOrthant u) :
    ∃ x : ℝ → State, x 0 = u ∧ IsSolution N x ∧
      (∀ t : ℝ, 0 ≤ t → load4 (encode (x t)) ≤ max 2 (load4 (encode u))) ∧
      ∀ y, y 0 = u → IsSolution N y → EqOn y x (Ici 0) := by
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn hi
  have p : ∀ i, 0 ≤ encode u i := fun i => div_nonneg (pos i) (factor_pos i).le
  obtain ⟨z,e,d,bound⟩ := forward_exists hb hu p
  refine ⟨fun t => restore (z t),by simp only [e,restore_encode],
    restore_forward hb hu d (fun t ht => (bound t ht).1),?_,?_⟩
  · intro t ht
    rw [encode_restore]
    exact (bound t ht).2
  intro y start sol t ht
  have eq := (encode_forward hb hu sol).unique d ((congrArg encode start).trans e.symm) ht
  exact (restore_encode (y t)).symm.trans (congrArg restore eq)


end
end AGlob.Entry

namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem eq_constant_term {b : ℝ} (hb : 0 < b) :
    (jacobian (eq4 b)).charpoly.coeff 0 = cd (pw b) (qw b) := by
  have a : U (eq4 b) = pw b := by simp [U,eq4,physical,scaleX,unit4,offsetX]
  have i : I (eq4 b) = kk*qw b := by simp [I,eq4,physical,scaleX,unit4,offsetX]
  have e : E (eq4 b) = qw b := by simp [E,eq4,physical,scaleX,unit4,offsetX]
  have v : V (eq4 b) = mm*qw b + nw b/ff := by simp [V,eq4,physical,scaleX,unit4,offsetX]
  have hv : pw b * V (eq4 b) = kk*qw b*(dd+qw b) := by
    rw [v,mul_add,pmq hb,pshift hb]
    ring
  have j : 1-I (eq4 b)-2*U (eq4 b)-V (eq4 b)-E (eq4 b) = -pw b := by
    rw [a,i,v,e]
    have k := ell_n hb.le
    unfold ell at k
    linarith only [k]
  rw [jacobian,charpoly_sparse,quartic_coeff_zero,j,a,i,e,ak]
  have d0 : -γ*qw b-δ_I = -(dd+qw b) := by change -1*qw b-dd = _; ring
  have d1 : -γ*(kk*qw b) = -(kk*qw b) := by rw [γ,neg_one_mul]
  rw [d0,d1]
  change _ = cd (pw b) (qw b)
  rw [show δ_E = ee from rfl,show δ_V = ff from rfl]
  unfold cd e1 mm
  linear_combination (ee*ff+c*ff+ee*ff*gg)*hv +
    (pw b*qw b*ff+qw b*(dd+qw b)*ff)*ck

theorem constant_term_pos {b : ℝ} (hb : 0 < b) (hu : b < 1) :
    0 < (jacobian (eq4 b)).charpoly.coeff 0 := by
  rw [eq_constant_term hb,cd,e1,pq_rel hb.le]
  have q := qw_pos hb hu.le
  have d := dd_pos
  have e := ee_pos
  have f := ff_pos
  have p := pw_pos hb
  have k := kk_pos
  have m := mm_pos
  have h : 0 < dd + qw b + qw b - b*(dd+qw b) := by
    linarith only [q,mul_pos (sub_pos.mpr hu) (add_pos d q)]
  positivity

theorem quartic_avoids_axis {a b d e : ℝ} (ep : 0 < e)
    (test : a*b*d - (d^2 + a^2*e) ≠ 0) (z : ℂ) (hz : z.re = 0) :
    (X^4 + C a * X^3 + C b * X^2 + C d * X + C e : ℝ[X]).eval₂
      Complex.ofRealHom z ≠ 0 := by
  intro root
  simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] at root
  change z^4 + (a:ℂ)*z^3 + (b:ℂ)*z^2 + (d:ℂ)*z + (e:ℂ) = 0 at root
  have re := congrArg Complex.re root
  have im := congrArg Complex.im root
  simp only [pow_succ,pow_zero,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,
    Complex.zero_im,hz,zero_mul,mul_zero,add_zero,one_mul] at re im
  have val : e = b*z.im^2 - z.im^4 := by linarith only [re]
  have nz : z.im ≠ 0 := by
    intro no
    rw [no] at val
    norm_num at val
    exact ep.ne val.symm
  have k : d = a*z.im^2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (show z.im * (d - a*z.im^2) = 0 by linarith only [im])).resolve_left nz)
  apply test
  rw [k,val]
  ring

/-- Hyperbolicity of the equilibrium. This excludes every purely
    imaginary root of the actual Jacobian polynomial, including zero. -/
def OffAxis (P : State) : Prop :=
  ∀ z : ℂ, z.re = 0 → (jacobian P).charpoly.eval₂ Complex.ofRealHom z ≠ 0

theorem equilibrium_off_axis {N N₀ : ℝ} (thr : IsHopfThreshold N₀)
    (hn : 0 < N) (hi : N < N₀) {P : State} (hp : IsPosEquilibrium N P) : OffAxis P := by
  have nonzero := thr.2.2.2 N hn hi P hp
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hi.trans thr.2.1)
  have ep : 0 < (jacobian P).charpoly.coeff 0 := by
    rw [eq_unique hb hu hp]; exact constant_term_pos hb hu
  obtain ⟨a,u,d,e,q⟩ : ∃ a u d e : ℝ, (jacobian P).charpoly =
      X^4 + C a * X^3 + C u * X^2 + C d * X + C e := by
    rw [jacobian,charpoly_sparse]
    exact ⟨_,_,_,_,rfl⟩
  rw [q,quartic_coeff_zero] at ep
  unfold routhHurwitz at nonzero
  simp only [q,quartic_coeff_zero,quartic_coeff_one,quartic_coeff_two,quartic_coeff_three] at nonzero
  unfold OffAxis
  rw [q]
  exact quartic_avoids_axis ep nonzero
end
end AGlob
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- All conclusions here are independent of any entry or return test. -/
theorem below_threshold :
    ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
      0.000819194611143281390411 < N₀ ∧ N₀ < 0.000819194611143281390412 ∧
      (∀ M, IsHopfThreshold M → M = N₀) ∧
      (∀ N : ℝ, 0 < N → N < N₀ →
        ∃ P, IsPosEquilibrium N P ∧ OffAxis P ∧
          (∀ Q, IsPosEquilibrium N Q → Q = P) ∧
          ∀ u, InNonnegOrthant u → ∃ x : ℝ → State, x 0 = u ∧ IsSolution N x ∧
            (∀ t : ℝ, 0 ≤ t → load4 (encode (x t)) ≤ max 2 (load4 (encode u))) ∧
            ∀ y, y 0 = u → IsSolution N y → EqOn y x (Ici 0)) := by
  obtain ⟨N₀,k,lo,hi⟩ := cutoff
  refine ⟨N₀,k,lo,hi,fun _ e => threshold_unique e k,?_⟩
  intro N hn hN
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hN.trans k.2.1)
  exact ⟨eq4 b,eq_pos hb hu,equilibrium_off_axis k hn hN (eq_pos hb hu),
    fun _ e => eq_unique hb hu e,fun _ pos => initial_value hn (hN.trans k.2.1) pos⟩

end
end AGlob.Entry


namespace AGlob
open Filter Set Topology
def omega4 (y : ℝ → Pt) : Set Pt := {x | MapClusterPt x atTop y}
theorem left_sign {f : ℝ → ℝ} {s t d : ℝ} (st : s < t)
    (h : ∀ u ∈ Icc s t, f u ≤ f t) (hd : HasDerivAt f d t) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have l : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  have r : ∀ᶠ u in 𝓝[<] t, s < u :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds st)
  filter_upwards [l,r] with u hu hv
  rw [slope_comm,slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h u ⟨hv.le,hu.le⟩)) (sub_nonneg.mpr hu.le)
end AGlob
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture
theorem period_image {x : ℝ → Pt} {T : ℝ} (hp : 0 < T) (per : ∀ t, x (t+T) = x t) :
    Set.range x = x '' Icc 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t,rfl⟩
  let k := ⌊t/T⌋
  have shift (u : ℝ) (i : ℤ) : x (u+i*T) = x u := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,per,ih]
    | pred i ih =>
      rw [← per (u+_ * T),Int.cast_sub,Int.cast_one,sub_mul,one_mul,
        ← add_sub_assoc,sub_add_cancel,ih]
  have low : (k:ℝ)*T ≤ t := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hi : t < ((k:ℝ)+1)*T := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨t-k*T,⟨by linarith,by linarith⟩,?_⟩
  exact (shift (t-k*T) k).symm.trans (by rw [sub_add_cancel])

structure PeriodicData (N T : ℝ) (x : ℝ → State) : Prop where
  sol : IsSolution N x
  pos : 0 < U (x 0)
  time : 0 < T
  period : ∀ t, x (t+T) = x t
  varying : ∃ t, x t ≠ x 0

def orbit (b : ℝ) (z : ℝ → Pt) := ∀ t, HasDerivAt z (rhs b (z t)) t
variable {b T H : ℝ} {x y : ℝ → Pt}

theorem orbit.ahead (a : orbit b x) : Ahead b x :=
  fun t _ => (a t).hasDerivWithinAt
/-- Uniform tracking on a fixed compact time interval for all nearby
    initial points. The bound depends only on the reference path. -/
theorem Walk.shadow (a : Walk b y H) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Walk b x H → dist (x 0) (y 0) < δ →
      ∀ t ∈ Icc 0 H, dist (x t) (y t) < ε := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image a.cont.norm
  let K := max 1 (A+1)
  let L := 30*K+4
  let R := min 1 ε
  have hk : 1 ≤ K := le_max_left _ _
  have pl : 0 ≤ L := by unfold L; linarith
  have pr : 0 < R := lt_min zero_lt_one he
  refine ⟨R/Real.exp (L*H),div_pos pr (Real.exp_pos _),?_⟩
  intro x d near t ht
  by_contra! h
  let B := {v | R ≤ dist (x v) (y v)}
  have closed : IsClosed (Icc 0 H ∩ B) :=
    ((show ContinuousOn (fun v => dist (x v) (y v)) (Icc 0 H) by simpa only [dist_eq_norm,Pi.sub_apply] using (d.cont.sub a.cont).norm)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ne : (Icc 0 H ∩ (Icc 0 H ∩ B)).Nonempty :=
    ⟨t,ht,ht,(min_le_right _ _).trans h⟩
  obtain ⟨s,⟨hs,_,bad⟩,first⟩ := (isCompact_Icc.inter_right closed).exists_isLeast ne
  have est := d.estimate a hk hs.1 hs.2 (by
    intro v hv
    have iv : v ∈ Icc 0 H := ⟨hv.1,hv.2.le.trans hs.2⟩
    have close : dist (x v) (y v) < R :=
      lt_of_not_ge (fun ge => hv.2.not_ge (first ⟨iv,iv,ge⟩))
    have cap : ‖y v‖ + 1 ≤ K :=
      (add_le_add_left (hA ⟨v,iv,rfl⟩) 1).trans (le_max_right _ _)
    rw [dist_eq_norm] at close
    exact ⟨(norm_le_norm_sub_add _ (y v)).trans (by
      linarith only [cap,close,show R ≤ 1 from min_le_left _ _]),by linarith⟩)
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 pl)
  exact (show R ≤ dist (x s) (y s) from bad).not_gt
    (est.trans_lt ((mul_le_mul_of_nonneg_left ex dist_nonneg).trans_lt
      ((lt_div_iff₀ (Real.exp_pos _)).mp near)))
theorem strict_crossing {f : ℝ → ℝ} {D T ρ : ℝ}
    (ht : 0 < T) (hr : 0 < ρ) (zero : f T = 0) (der : HasDerivAt f D T)
    (neg : D < 0) :
    ∃ l u, 0 < l ∧ l < T ∧ T < u ∧ T-ρ < l ∧ u < T+ρ ∧ 0 < f l ∧ f u < 0 := by
  obtain ⟨le,ri⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp der
  obtain ⟨l,⟨pl,lt⟩,sl⟩ := ((show ∀ᶠ v in 𝓝[<] T, v ∈ Ioo (max 0 (T-ρ)) T from
    Ioo_mem_nhdsLT (max_lt ht (by linarith))).and (le.eventually (gt_mem_nhds neg))).exists
  obtain ⟨u,⟨tu,small⟩,su⟩ := ((show ∀ᶠ v in 𝓝[>] T, v ∈ Ioo T (T+ρ) from
    Ioo_mem_nhdsGT (by linarith)).and (ri.eventually (gt_mem_nhds neg))).exists
  change slope f T l < 0 at sl
  change slope f T u < 0 at su
  rw [slope_comm,slope_def_field,zero,div_lt_iff₀ (sub_pos.mpr lt)] at sl
  rw [slope_def_field,zero,div_lt_iff₀ (sub_pos.mpr tu)] at su
  exact ⟨l,u,(max_lt_iff.mp pl).1,lt,tu,(max_lt_iff.mp pl).2,small,by linarith,by linarith⟩

theorem restore_orbit (bp : 0 < b) (hu : b < 1) {g : ℝ → Pt} (a : orbit b g) (t : ℝ) :
    HasDerivAt (fun v => restore (g v))
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (restore (g t))) t := by
  rw [restore_field bp hu]
  apply hasDerivAt_pi.mpr
  intro i
  exact (hasDerivAt_pi.mp (a t) i).const_mul (factor i)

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


end
end AGlob.Entry
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {b T : ℝ} {y : ℝ → Pt}

/-- Glue a closed solution segment at its endpoints. Both one-sided
    derivatives equal the field at the common endpoint. -/
theorem Walk.repeat_loop (w : Walk b y T) (ht : 0 < T) (close : y T = y 0) :
    ∃ z, orbit b z ∧ z 0 = y 0 ∧ Function.Periodic z T := by
  let z := fun t => y (toIcoMod ht 0 t)
  have periodic : Function.Periodic z T := fun t => congrArg y (toIcoMod_add_right ht _ t)
  have onseg : EqOn z y (Icc 0 T) := by
    intro t h
    rcases h.2.eq_or_lt with e|lt
    · subst t
      change y (toIcoMod ht 0 T) = y T
      rw [show toIcoMod ht 0 T = 0 by simpa using toIcoMod_apply_right ht 0,close]
    · exact congrArg y ((toIcoMod_eq_self ht).mpr ⟨h.1,by simpa⟩)
  have wz : Walk b z T := by
    intro t h
    rw [onseg h]
    exact (w t h).congr (fun _ hs => onseg hs) (onseg h)
  have left : HasDerivWithinAt z (rhs b (z 0)) (Icc (-T) 0) 0 := by
    have mv : MapsTo (fun t => t+T) (Icc (-T) 0) (Icc 0 T) := by
      intro t h
      constructor <;> linarith [h.1,h.2]
    have zero : (0:ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr ht.le,le_rfl⟩
    have d := (wz _ (mv zero)).scomp 0
      (((hasDerivAt_id' (0:ℝ)).add_const T).hasDerivWithinAt) mv
    rw [one_smul,periodic 0] at d
    exact d.congr (fun t _ => (periodic t).symm) (periodic 0).symm
  have onhalf (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt z (rhs b (z s)) s := by
    rcases hs.1.eq_or_lt with e|lt
    · subst s
      apply (left.union (wz 0 (left_mem_Icc.mpr ht.le))).hasDerivAt
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr ht.le) ht.le]
      exact Icc_mem_nhds (neg_lt_zero.mpr ht) ht
    · exact (wz s ⟨lt.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds lt hs.2)
  refine ⟨z,?_,onseg (left_mem_Icc.mpr ht.le),periodic⟩
  intro t
  let k := toIcoDiv ht 0 t
  have shift : Function.Periodic z (k • T) := periodic.zsmul k
  have hm : t - k • T ∈ Ico 0 T := by
    rw [show t-k • T = toIcoMod ht 0 t from self_sub_toIcoDiv_zsmul ht 0 t]
    exact toIcoMod_mem_Ico' ht _
  have der := (onhalf _ hm).comp_sub_const t (k • T)
  simpa only [shift.sub_eq] using der

theorem loss_bound (bp : 0 < b) (hu : b < 1) (x : Pt)
    (pos : ∀ i, 0 < x i) (i : Fin 4) : 0 ≤ rhs b x i + loss x i * x i := by
  have shift : 0 < shiftQ b := mul_pos (sub_pos.mpr hu) (div_pos (qw_pos bp hu.le) bp)
  fin_cases i <;> simp [rhs,loss]
  · linarith
  · exact (mul_pos (mul_pos gg_pos (pos 3)) (pos 0)).le
  · linarith only [mul_pos ee_pos (pos 1)]
  · linarith only [mul_pos ff_pos (pos 1),mul_pos ff_pos shift]

theorem orbit.stays_positive (a : orbit b y) (bp : 0 < b) (hu : b < 1)
    (start : ∀ i, 0 < y 0 i) (v : ℝ) (hv : 0 ≤ v) (i : Fin 4) : 0 < y v i := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (a t).continuousAt)
  let bad := {s : ℝ | ∃ j, y s j ≤ 0}
  have closed : IsClosed bad := by
    unfold bad
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite (fun j => isClosed_le
      ((continuous_apply j).comp cy) continuous_const)
  by_contra! h
  obtain ⟨t,⟨ht,j,zero⟩,first⟩ := (isCompact_Icc.inter_right closed).exists_isLeast
    (show (Icc 0 v ∩ bad).Nonempty from ⟨v,⟨hv,le_rfl⟩,i,h⟩)
  have before (s : ℝ) (hs : s ∈ Ioo 0 t) (k : Fin 4) : 0 < y s k :=
    lt_of_not_ge (fun no => hs.2.not_ge
      (first ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,k,no⟩))
  have lc : Continuous (fun s => loss (y s) j) := by
    have cl : Continuous (fun u => loss u j) := by
      fin_cases j <;> simp [loss,kon] <;> fun_prop
    exact cl.comp cy
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=t)).bddAbove_image lc.continuousOn
  let f := fun s => y s j * Real.exp (C*s)
  let df := fun s => (rhs b (y s) j + C*y s j)*Real.exp (C*s)
  have d (s : ℝ) : HasDerivAt f (df s) s := by
    apply ((hasDerivAt_pi.mp (a s) j).fun_mul
      (((hasDerivAt_id' s).const_mul C).exp)).congr_deriv
    unfold df; ring
  have mono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=df) (convex_Icc 0 t)
      (fun s _ => (d s).continuousAt.continuousWithinAt)
      (fun s _ => (d s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have cap : loss (y s) j ≤ C := hC ⟨s,⟨hs.1.le,hs.2.le⟩,rfl⟩
    exact mul_nonneg ((loss_bound bp hu _ (before s hs) j).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right cap (before s hs j).le) _))
      (Real.exp_pos _).le
  exact (mul_pos (start j) (Real.exp_pos (C*0))).not_ge
    ((mono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1).trans
      (mul_nonpos_of_nonpos_of_nonneg zero (Real.exp_pos _).le))

theorem orbit.positive_periodic (a : orbit b y) (bp : 0 < b) (hu : b < 1)
    (start : ∀ i, 0 < y 0 i) (ht : 0 < T) (per : ∀ t, y (t+T) = y t)
    (t : ℝ) (i : Fin 4) : 0 < y t i := by
  obtain ⟨v,hv,eq⟩ := (show y t ∈ y '' Icc 0 T by
    rw [← period_image ht per]; exact ⟨t,rfl⟩)
  rw [← eq]
  exact a.stays_positive bp hu start v hv.1 i
end
end AGlob.Entry


/-! Exact trigonometric polynomials in the normal form A(cos t) + sin t * B(cos t).
The bounds use the integer coefficient sums after the identity sin² = 1 - cos²
has been used for every product. -/
namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Coeff := List ℤ

def plus : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) (p : Coeff) := p.map (a * ·)

def prod (q : Coeff) : Coeff → Coeff
  | [] => []
  | a::p => plus (scale a q) (0::prod q p)

def deriv : Coeff → Coeff
  | [] => []
  | _::p => plus p (0::deriv p)

def mass : Coeff → ℕ
  | [] => 0
  | a::p => a.natAbs + mass p

noncomputable def val (x : ℝ) : Coeff → ℝ
  | [] => 0
  | a::p => (a:ℝ) + x * val x p

theorem val_plus (x : ℝ) (p q : Coeff) : val x (plus p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      simp only [plus,val,ih,Int.cast_add]
      ring

theorem val_scale (x : ℝ) (a : ℤ) (p : Coeff) : val x (scale a p) = (a:ℝ) * val x p := by
  induction p with
  | nil => simp [val,scale]
  | cons b p ih =>
    simp only [scale,List.map_cons,val,Int.cast_mul] at *
    rw [ih]
    ring

theorem val_prod (x : ℝ) (p q : Coeff) : val x (prod q p) = val x p * val x q := by
  induction p with
  | nil => simp [prod,val]
  | cons a p ih =>
    rw [prod,val_plus,val_scale,val,ih,val]
    push_cast
    ring

theorem val_deriv (p : Coeff) (t : ℝ) :
    HasDerivAt (fun s => val (Real.cos s) p) (-Real.sin t * val (Real.cos t) (deriv p)) t := by
  induction p with
  | nil => simp [deriv,val,hasDerivAt_const]
  | cons a p ih =>
    simp only [val,deriv,val_plus]
    apply (((Real.hasDerivAt_cos t).fun_mul ih).const_add (a:ℝ)).congr_deriv
    push_cast
    ring

theorem val_bound (p : Coeff) (t : ℝ) : |val (Real.cos t) p| ≤ (mass p:ℝ) := by
  induction p with
  | nil => simp [mass,val]
  | cons a p ih =>
    rw [mass,Nat.cast_add,val]
    have e : (a.natAbs:ℝ) = |(a:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih

structure Harm where
  a : Coeff
  b : Coeff
  den : ℕ
  hp : 0 < den
  deriving Repr

namespace Harm
def lit (n : ℤ) (d : ℕ) (h : 0 < d := by decide) : Harm := ⟨[n],[],d,h⟩

def minus (p : Harm) : Harm := ⟨scale (-1) p.a,scale (-1) p.b,p.den,p.hp⟩
def add (p q : Harm) : Harm :=
  ⟨plus (scale q.den p.a) (scale p.den q.a),
   plus (scale q.den p.b) (scale p.den q.b),p.den*q.den,Nat.mul_pos p.hp q.hp⟩
def mul (p q : Harm) : Harm :=
  let c := prod q.b p.b
  ⟨plus (prod q.a p.a) (plus c (0::0::scale (-1) c)),
   plus (prod q.b p.a) (prod q.a p.b),p.den*q.den,Nat.mul_pos p.hp q.hp⟩

instance : Add Harm := ⟨add⟩
instance : Neg Harm := ⟨minus⟩
instance : Sub Harm := ⟨fun p q => add p (minus q)⟩
instance : Mul Harm := ⟨mul⟩

def dot (p : Harm) : Harm :=
  ⟨plus (0::p.b) (plus (scale (-1) (deriv p.b)) (0::0::deriv p.b)),
   scale (-1) (deriv p.a),p.den,p.hp⟩

noncomputable def ev (p : Harm) (t : ℝ) :=
  (val (Real.cos t) p.a + Real.sin t * val (Real.cos t) p.b) / p.den

theorem den_pos (p : Harm) : 0 < (p.den : ℝ) := by exact_mod_cast p.hp

@[simp] theorem ev_lit (n : ℤ) (d : ℕ) (h : 0 < d) (t : ℝ) :
    ev (lit n d h) t = (n:ℝ) / d := by simp [lit,ev,val]

@[simp] theorem ev_neg (p : Harm) (t : ℝ) : ev (-p) t = -ev p t := by
  change ev (minus p) t = _
  simp [ev,minus,val_scale]
  ring

@[simp] theorem ev_add (p q : Harm) (t : ℝ) : ev (p+q) t = ev p t + ev q t := by
  change ev (add p q) t = _
  simp only [ev,add,val_plus,val_scale,Int.cast_natCast,Nat.cast_mul]
  have hp := (den_pos p).ne'
  have hq := (den_pos q).ne'
  field_simp
  ring

@[simp] theorem ev_sub (p q : Harm) (t : ℝ) : ev (p-q) t = ev p t - ev q t := by
  change ev (p + -q) t = _
  rw [ev_add,ev_neg,sub_eq_add_neg]

@[simp] theorem ev_mul (p q : Harm) (t : ℝ) : ev (p*q) t = ev p t * ev q t := by
  change ev (mul p q) t = _
  simp only [ev,mul,val_plus,val_prod,val_scale,val,Int.cast_zero,Int.cast_neg,Int.cast_one,Nat.cast_mul,div_mul_div_comm]
  congr 1
  linear_combination -(val (Real.cos t) p.b * val (Real.cos t) q.b) * (Real.sin_sq_add_cos_sq t)

theorem diff (p : Harm) (t : ℝ) : HasDerivAt p.ev (p.dot.ev t) t := by
  apply (((val_deriv p.a t).fun_add ((Real.hasDerivAt_sin t).fun_mul
    (val_deriv p.b t))).div_const (p.den:ℝ)).congr_deriv
  simp only [ev,dot,val_plus,val_scale,val,Int.cast_zero,Int.cast_neg,Int.cast_one]
  congr 1
  linear_combination -(val (Real.cos t) (deriv p.b)) * (Real.sin_sq_add_cos_sq t)

theorem cont (p : Harm) : Continuous p.ev :=
  continuous_iff_continuousAt.mpr fun t => (diff p t).continuousAt

theorem per (p : Harm) : Function.Periodic p.ev (2*Real.pi) := by
  intro t
  simp only [ev,Real.cos_periodic t,Real.sin_periodic t]

def small (p : Harm) (n d : ℕ) : Bool := decide ((mass p.a + mass p.b)*d ≤ n*p.den)

theorem sound (p : Harm) {n d : ℕ} (h : small p n d) (hd : 0 < d) (t : ℝ) :
    |ev p t| ≤ (n:ℝ)/d := by
  have cmp : (mass p.a + mass p.b)*d ≤ n*p.den := of_decide_eq_true h
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [ev,abs_div,abs_of_pos (den_pos p)]
  apply le_trans (b:=(↑(mass p.a + mass p.b):ℝ)/p.den)
  · apply div_le_div_of_nonneg_right _ (den_pos p).le
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add (val_bound p.a t) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (val_bound p.b t)
  · rw [div_le_div_iff₀ (den_pos p) pos]
    exact_mod_cast cmp
end Harm
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Harm
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace Seed

def den : ℕ := 10^96
theorem denP : 0 < den := by decide

def P : Fin 4 → Harm :=
  ![⟨[265431625763832529950553651139711924236665462756651413570984901561460329834876139418717660368697, -955591203864739642082912982048836463182016912259380160326788626765036789757689728630, -47096914111754177459844486739142714988442561369698930560286758916923851947, -487039710546523192495651733188052479268915715816362331777207234, -1454420553080379960456281863347619368026451446260569, 59921108122996877567176548066984539909995, 1474339769176797655522876354324, 18412130157131704937],[-4259062683489576555657149234363006664499032704538915763756811017390969333021227180016, -10627162177476426160914454812417700023717359384199856747496180159616567894, 340477954015960574127713080413734246362785012587418388367829117, 7823081291315262801910220263831488574203112939526630, 91496545263398460304676163402844870727427, 355403128030306908643780484027, -10317978427309918362],den,denP⟩,
  ⟨[733597564995573643779381542901380886133973786700455667489455057322772520909601299843896445635193, 20004064194124197752226562360471900875769505795532331799169022340551959021383454428394, 27054759692209950363603050659395445528594307824074355877156531380425398175, -8977367080447469205516838666333906538402486577656190284832486563, -259582810003828306066954935563968635179418245254934824, -3947095818909547502317522559790086083238621, -24913735306976307617654460712418, 443947294926346177913],[-21062763911156001940687794513235864322011581394759995067951410381752724349813314694918, -708153510602560007171067055820820610171182738788976690606492024323288448491, -11233455786269049296647121417287181517389186010820159269977936712, -48704148781104160211589457666785919833603634021987929, 2286055011579212136525754157833811844820545, 71361306870491812938261407763324, 1132212049268738449475],den,denP⟩,
  ⟨[733597564995573643779255380205530818556513917268203075796943655792156110726999050367211373724696, 20004064194124197752218018421921157086196360175574946682500309405554133512385064557827, 279380151392345105283149407634410654577636053989719571631822085381609672998, 2414550987210916892007829163696799488352407483938120534108738743, -2906103112927007718545916944003015778534825422828109, -556560039570109667493886536476731555724665, -11628599026599855238767923966602, -142813473004891755134],[901609515259855297492803270420904886749049251800687795199431690, -119821248404716356443841707252179448104732684044061347113467515610379659145, -3606438061039421189970891070310048306256982189035561870839686163, -60943774324204846380434216971664181540640917115380925, -644022747142481478429686090432028569218252, -2102895265006661811623930626518, 79609685453845019301],den,denP⟩,
  ⟨[834921738433219993267082380238811913748983374164770175800326869580641903005688088158888568352701, 22793716893862233484832730149585151621147390874996998766116350596351015074316141607806, 230332767403588064546093957923333431455231292004086972882436875349111885261, -2906161298970389817561056879821295031371143410377927304584847538, -161875188829781978647097515524822283707680893098656783, -3519592646827329973661775312434029274101480, -48600411577757962004528075270519, -365785680208291078598],[-17410586271794133410157634024597008829891892802987116955786847099917183998217818579007, -634342276862946380819420364137782193792640359518372256603532247891042405269, -12630395657274009877017047343971922838635644334978360035356382298, -152451501222917476377657175738076240842067209959105666, -533620608737571468928459790268867169886373, 24638605894276704370439098903681, 721949869654384437200],den,denP⟩]

def V : Fin 4 → Harm :=
  ![⟨[1958149750420696940985277134753840750716855499418776321781640194993615136960652516954, -360758061956580658185323945926524552405577121822853324381443864340404803562553070876196302733239, -6270663408913056931970783947963683645653212101576897378893282170074750709619607648163, 2021588585340911629166001236151955378928090884299326386466349958138274394, 2008772232285278956175693305345896808504145159320236922051718615, 48596531894108505500197376450187012617584904987793307, 598918363479848758635309450426129938618589, 1135233442459886549426549263997],[-142685783919677808476208595364356334429753335813231966705427316229021657871546875896004783152034, 5859576166066932593033885939743167700307995384121999876804609458849883907411095354592, 158435425811458544977853641470283341300486387158992474060471691155327154024, 1991825763799287466074637089591721111190536786851329970609628188, 852202922710829652469888670379642425155986137418172, -543474692724747426954115819968132475031877, -13081998945557879301751314443038],den,denP⟩,
  ⟨[51863827429021692509950406870557646851722824342927912248378529077932268925656168902193, -547851544891676238814256816848652442814923499788886682222082093117491538994782484315662384211195, -101376049018307803499174348696862493604219357648461503772246158999459752055586105856592, -3822889911872653126208173690017946729683154484397793578991459480415504604783, -66222614286188548121400825499509101889175173426062116473723577166, -146590222338000065826540333349120574075612074897575165, 23992416336469282682141604896379653297644668, 737774648284848139857732283194352],[-2522974496027785365326213741657491843222524760359015645510814890653981565711198430709290343528424, -74777341243927408301142578613880714317716735287561450420693519234880178847731049648621, 294498915220508976519994913148013922380114728914345572359196779575135416108, 66565599189517620553480910494317136390421403834198743000095506645, 2021710235289003338596938596296773715724330305501219128, 32389143229120844410409420362471462201523453, 167821420825582844327586549172500],den,denP⟩,
  ⟨[-3984993028058989468229493689402162093292650757615481685421053773174382845195902568624, 1000000000000000000000324732113253716342437515252693249305601157261805261452728629316099229736797, 10321591895853560457149863404352398785515693237829151887595152268491710654592700086466, -432976151004955123249707211835722076302783753128363534996800131547067066543, -18495544466211527455493181024315195276338868799670810998078642051, -375750106332397398511107239870967697998399855683302542, -4415091041036614615585669789454382698198614, -9022298416767598112053261481693],[-1470050264893655306658685950113630279723119749872380060444607723794547928827988350622187265274061, -53041632821883652382172336031855445430109722361367413262690682048061908987147791589484, -1073174327468413124099252169277253025669078081185537834833294012332925079925, -11332028556453925421509790038575612710548153397515196203501107401, 43528276245967613495330500258828491729933801729758450, 4496605190496864566521739675794219821749095, 101322844460818929180954894738264],den,denP⟩,
  ⟨[36277783093390878651508996547378327173813967736670313360637203379405856456076337104565, -140007552453527298399005901046579803652199557703302589283888512645618703323795218411341957049631, -70203960347046175782283277399523043312651709607354331897050506898961263727169034611995, -3220367257214431763041706124651467619730584588907899601134951937728943853394, -77181627661311590081218056852549253872543710948420994390884122088, -1075791829672026976699838383691718717496824865427934488, -3713372143617482235736574544986365495704307, 243381463445293188948254884547225],[-2545407539957985494249778873117248542473892567631448864480292678497735552946346017930110908060055, -97274535130122475374268622839464356529993232846065484046658683119815727600479949144499, -1253474152370589924127730326616791564136846941555548206724540232042728543817, 17099157884352682989706146494581626012397971375712965100866574276, 1159853679986620053782583116280411464790090649457987373, 28819239793178576475948311223771705141138648, 440796047973203904983753578067686],den,denP⟩]

def S : Fin 4 → Harm :=
  ![⟨[180526651219710720626352543481215674309695495160295311126928335421832759410555085906796157685590],[],den,denP⟩,
  ⟨[-536330105428745888558984595397482575293904924567089476817131522223847855209868062482280320485746],[],den,denP⟩,
  ⟨[1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],[],den,denP⟩,
  ⟨[-699977081458000843117244032154403024120611465533057111026798706556996305820902447272877428759371],[],den,denP⟩]

def W : Fin 4 → Harm :=
  ![⟨[1395199464583836575239893454678885206216549401277667123029479120920639297767454145250535823203],[],den,denP⟩,
  ⟨[-487819877998367674145346135161324502873207002302630328905063531292085238999504728828933504233522],[],den,denP⟩,
  ⟨[55578611540709375360391734214057262345151214950269675576688239119203098654837045806377040230328],[],den,denP⟩,
  ⟨[1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],[],den,denP⟩]

def L : Fin 4 → Fin 4 → Harm :=
  ![![⟨[0, -286050235743263054432015494352678343119641905322239881219843092011087825681981966615476646032335],[5940129310397959901218717574835387565029267842750515418316106389409855786930908837019619580790330],den,denP⟩,
  ⟨[0, -652240504253411700993089249906619468554327748516019365383088016995609527431938213851724889219405],[113008251031973158023508678679259724850599380000266049697433520367319153501626468716608823137262],den,denP⟩,
  ⟨[0, -501117637114901571149077849830238150390166395155786995974463824528000194437326631673879379479356],[-942296136946588997487662423236609751891813491306972126592503131419825448891183563769773613425325],den,denP⟩,
  ⟨[0, -289925363585332745905881190178724720107358941810823782817864381536308570019009261329971664396099],[99211516949465619003562369303752019520972584152319391659328420019548895775046251423880304132567],den,denP⟩],
  ![⟨[0, -1746136555796199944234477085541017372168648829939835513076953245021211679417276562593421326054449],[-2852958742131961711888644989971454563662090827764397439239520477309128884504648568640922616985215],den,denP⟩,
  ⟨[0, 267575226170278670170715239442256858055299827831276160558689721583824643433703819427947311286582],[-258891472142813812157599428975366558330193957986290421705258650303268291536855912687722787219947],den,denP⟩,
  ⟨[0, 531141687276983318578142282407553208256074022916647848880977637777275219293410613677782006274396],[279687340962690784873027464230462031599364754622270313538813494662866879650185267275347394629966],den,denP⟩,
  ⟨[0, 103444605463263705718862135908372703256810342373402817000436007847881277188496235413763301259694],[-137856593922242272394792471929769548281689450298443468437218384008383573553450489598223948765633],den,denP⟩],
  ![⟨[1707146674835524049925723929521137132061768757582113158441553186916584204510607046280705484161244],[],den,denP⟩,
  ⟨[-229190167537264744529052573199571491377849061263752372669386061578734786100738609785164842880533],[],den,denP⟩,
  ⟨[470655558886848293171931691204475033189489794401577142616422234682970851789496436550169383448276],[],den,denP⟩,
  ⟨[-140343712169998142762264246189884484808144973964620191601118255296607961787937552331083870147682],[],den,denP⟩],
  ![⟨[701526718279336284048331611941471438843926296946169249348151079495926208786495316937220434319487],[],den,denP⟩,
  ⟨[-690644432614122110513854671502513828806719200883470511732756474382776701764013286523040995837160],[],den,denP⟩,
  ⟨[-32337010839416026753009660599636055175147584202826305338609895119167140042902535388421029036518],[],den,denP⟩,
  ⟨[663908393604024113543412177614535469146979322513354641069304649832059537724484277357484566858539],[],den,denP⟩]]
def wNum : ℕ := 1188783044677366860137158458608482724550130665027570044804513128646270416307204690565973875629843
def wH : Harm := lit wNum den denP
def rhoNum : ℕ := 20004064194124197752219787111657110184383050793841020720210915278815783752567627324067
def rhoH : Harm := lit rhoNum den denP
def sigmaNum : ℕ := 99038893765652430258625929112089228398190826785515341741822010059269412644
def sigmaH : Harm := lit sigmaNum den denP
def muNum : ℕ := 1734562778932216970559750377741619751984077476983981032010846002536390943967597338584368950238022
def muH : Harm := lit muNum den denP
def nuNum : ℕ := 11038656411827189203170273847909172950392328372534020330761783110891932617970975409836947794634980
def nuH : Harm := lit nuNum den denP
def rhoI : Harm := lit den rhoNum
def kH : Harm := lit 112903 1357960000
def gH : Harm := lit 97242365031 7419350000
def mH : Harm := lit 10978954739094993 10075180526000000000
def hH : Harm := lit 4126766796597465630203555168093 5489477369547496500000000000000
def dH : Harm := lit 322581 100000
def eH : Harm := lit 112903 100000
def fH : Harm := lit 148387 20000

abbrev HV := Fin 4 → Harm

def field (X : HV) : HV :=
  ![X 0 * (lit 1 1 - X 0 - (kH * X 1 + X 2 + mH * X 3)),
    gH * X 3 * X 0 - (dH + X 2) * X 1, eH * (X 1 - X 2), fH * (X 1 - X 3) + hH]

def jac (X Y : HV) : HV :=
  ![Y 0 * (lit 1 1 - X 0 - (kH * X 1 + X 2 + mH * X 3)) -
      X 0 * (Y 0 + (kH * Y 1 + Y 2 + mH * Y 3)),
    gH * (Y 3 * X 0 + X 3 * Y 0) - (dH + X 2) * Y 1 - Y 2 * X 1,
    eH * (Y 1 - Y 2), fH * (Y 1 - Y 3)]

def R₀ (i : Fin 4) := field P i - wH * (P i).dot
def R₁ (i : Fin 4) := jac P V i - wH * (V i).dot + sigmaH * V i
def R₂ (i : Fin 4) := jac P S i + muH * S i
def R₃ (i : Fin 4) := jac P W i + nuH * W i

def col : Fin 4 → HV := ![fun i => rhoI * (P i).dot, V, S, W]

def approx (i j : Fin 4) : Harm :=
  L i 0 * col j 0 + L i 1 * col j 1 + L i 2 * col j 2 + L i 3 * col j 3 -
    if i = j then lit 1 1 else lit 0 1

end Seed
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Seed
set_option maxRecDepth 16384

theorem testP (i : Fin 4) : (P i - Harm.lit 1 2).small 4 10 := by
  fin_cases i <;> decide +kernel
theorem testV (i : Fin 4) : (V i).small 6 1 := by
  fin_cases i <;> decide +kernel
theorem testD (i : Fin 4) : (V i).dot.small 6 1 := by
  fin_cases i <;> decide +kernel
theorem testS (i : Fin 4) : (S i).small 1 1 := by
  fin_cases i <;> decide +kernel
theorem testW (i : Fin 4) : (W i).small 1 1 := by
  fin_cases i <;> decide +kernel
theorem testR₀ (i : Fin 4) : (R₀ i).small 1 (10^68) := by
  fin_cases i <;> decide +kernel
theorem testR₁ (i : Fin 4) : (R₁ i).small 1 (10^31) := by
  fin_cases i <;> decide +kernel
theorem testR₂ (i : Fin 4) : (R₂ i).small 1 4000 := by
  fin_cases i <;> decide +kernel
theorem testR₃ (i : Fin 4) : (R₃ i).small 1 4000 := by
  fin_cases i <;> decide +kernel
theorem testL (i j : Fin 4) : (L i j).small 8 1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem testA (i j : Fin 4) : (approx i j).small 1 100 := by
  fin_cases i <;> fin_cases j <;> decide +kernel
end Seed
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


def target : ℝ := 0.000819194611143281390411

def flow (N : ℝ) (x : Pt) : Pt :=
  ![x 0*(1-x 0-kon x),gg*x 3*x 0-(dd+x 2)*x 1,
    ee*(x 1-x 2),ff*(x 1-x 3)+N/mm]

theorem flow_eq {b : ℝ} (bp : 0 < b) : flow (nw b) = rhs b := by
  have shift : nw b/mm = ff*shiftQ b := by
    have e := n_shift bp
    have e' : qw b / b - qw b = shiftQ b := by
      unfold shiftQ
      field_simp
    rw [e'] at e
    rw [div_eq_iff ff_pos.ne'] at e
    rw [div_eq_iff mm_pos.ne',e]
    ring
  funext x i
  fin_cases i <;> simp [flow,rhs,shift]; ring

def jac (x y : Pt) : Pt :=
  ![y 0 * (1 - x 0 - kon x) - x 0 * (y 0 + kon y),
    gg * (y 3 * x 0 + x 3 * y 0) - (dd + x 2) * y 1 - y 2 * x 1,
    ee * (y 1 - y 2), ff * (y 1 - y 3)]

def quad (x : Pt) : Pt :=
  ![-x 0 * (x 0 + kon x),gg * x 3 * x 0 - x 2 * x 1,0,0]

def blend (A : Fin 4 → Pt) (h : Pt) : Pt := fun i =>
  A 0 i*h 0 + A 1 i*h 1 + A 2 i*h 2 + A 3 i*h 3

def row (v x : Pt) : ℝ := v 0*x 0 + v 1*x 1 + v 2*x 2 + v 3*x 3

structure Frame where
  w : ℝ
  r : ℝ
  σ : ℝ
  μ : ℝ
  ν : ℝ
  P : ℝ → Pt
  D : ℝ → Pt
  V : ℝ → Pt
  E : ℝ → Pt
  S : Pt
  W : Pt
  L : ℝ → Fin 4 → Pt

namespace Frame
variable (a : Frame)

def core (t : ℝ) : Fin 4 → Pt := ![fun i => (a.r)⁻¹*a.D t i,a.V t,a.S,a.W]
def r0 (N t : ℝ) : Pt := fun i => flow N (a.P t) i - a.w*a.D t i
def r1 (t : ℝ) : Pt := fun i => jac (a.P t) (a.V t) i - a.w*a.E t i + a.σ*a.V t i
def r2 (t : ℝ) : Pt := fun i => jac (a.P t) a.S i + a.μ*a.S i
def r3 (t : ℝ) : Pt := fun i => jac (a.P t) a.W i + a.ν*a.W i

/-- Finite checks required for the coordinate chart. No hypothesis refers
    to an orbit of the differential equation or to a return map. -/
structure Valid (N : ℝ) : Prop where
  wp : 1 ≤ a.w
  wu : a.w ≤ 2
  rp : 1/10^11 ≤ a.r
  ru : a.r ≤ 1/10^5
  sp : 1/10^23 ≤ a.σ
  su : a.σ ≤ 1/10^11
  mp : 1 ≤ a.μ
  mu : a.μ ≤ 12
  np : 1 ≤ a.ν
  nu : a.ν ≤ 12
  pD : ∀ t, HasDerivAt a.P (a.D t) t
  vE : ∀ t, HasDerivAt a.V (a.E t) t
  dC : Continuous a.D
  eC : Continuous a.E
  pT : Function.Periodic a.P (2*Real.pi)
  vT : Function.Periodic a.V (2*Real.pi)
  positive : ∀ t i, 1/10 ≤ a.P t i
  Vb : ∀ t, ‖a.V t‖ ≤ 6
  Eb : ∀ t, ‖a.E t‖ ≤ 6
  Sb : ‖a.S‖ ≤ 1
  Wb : ‖a.W‖ ≤ 1
  Lb : ∀ t i, ‖a.L t i‖ ≤ 8
  left : ∀ t i j, |row (a.L t i) (a.core t j) - (if i = j then 1 else 0)| ≤ 1/100
  residual : ∀ t, ‖a.r0 N t‖ ≤ 1/10^68
  radial : ∀ t, ‖a.r1 t‖ ≤ 1/10^31
  stableS : ∀ t, ‖a.r2 t‖ ≤ 1/4000
  stableW : ∀ t, ‖a.r3 t‖ ≤ 1/4000
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section

namespace Seed

def evalV (x : HV) (t : ℝ) : Pt := fun i => (x i).ev t
def tangent (x : HV) (t : ℝ) : Pt := fun i => (x i).dot.ev t

def model : Frame where
  w := (wNum:ℝ) / den
  r := (rhoNum:ℝ) / den
  σ := (sigmaNum:ℝ) / den
  μ := (muNum:ℝ) / den
  ν := (nuNum:ℝ) / den
  P := evalV P
  V := evalV V
  D := tangent P
  E := tangent V
  S := evalV S 0
  W := evalV W 0
  L := fun t i => evalV (L i) t

theorem k_eq (t : ℝ) : kH.ev t = kk := by norm_num [kH,kk,ee]
theorem g_eq (t : ℝ) : gH.ev t = gg := by norm_num [gH,gg,dd,ff]
theorem d_eq (t : ℝ) : dH.ev t = dd := by norm_num [dH,dd]
theorem m_eq (t : ℝ) : mH.ev t = mm := by norm_num [mH,mm,kk,ee,gg,dd,ff]
theorem e_eq (t : ℝ) : eH.ev t = ee := by norm_num [eH,ee]
theorem f_eq (t : ℝ) : fH.ev t = ff := by norm_num [fH,ff]
theorem h_eq (t : ℝ) : hH.ev t = target/mm := by norm_num [target,hH,mm,kk,ee,gg,dd,ff]

theorem w_eq (t : ℝ) : wH.ev t = model.w := by simp [wH,model]
theorem i_eq (t : ℝ) : rhoI.ev t = model.r⁻¹ := by simp [rhoI,model]
theorem s_eq (t : ℝ) : sigmaH.ev t = model.σ := by simp [sigmaH,model]
theorem mu_eq (t : ℝ) : muH.ev t = model.μ := by simp [muH,model]
theorem nu_eq (t : ℝ) : nuH.ev t = model.ν := by simp [nuH,model]

theorem S_eq (t : ℝ) : evalV S t = model.S := by
  funext i
  fin_cases i <;> simp [evalV,S,model,Harm.ev,val]

theorem W_eq (t : ℝ) : evalV W t = model.W := by
  funext i
  fin_cases i <;> simp [evalV,W,model,Harm.ev,val]

theorem field_eq (x : HV) (t : ℝ) (i : Fin 4) :
    (field x i).ev t = flow target (evalV x t) i := by
  fin_cases i <;> simp [field,flow,evalV,kon,k_eq,g_eq,m_eq,h_eq,d_eq,e_eq,f_eq]

theorem jac_eq (x y : HV) (t : ℝ) (i : Fin 4) :
    (jac x y i).ev t = Rotor.jac (evalV x t) (evalV y t) i := by
  fin_cases i <;> simp [jac,Rotor.jac,evalV,kon,k_eq,g_eq,m_eq,d_eq,e_eq,f_eq]

theorem R₀_eq (t : ℝ) (i : Fin 4) : (R₀ i).ev t = model.r0 target t i := by
  rw [R₀,Harm.ev_sub,field_eq,Harm.ev_mul,w_eq]
  rfl
theorem R₁_eq (t : ℝ) (i : Fin 4) : (R₁ i).ev t = model.r1 t i := by
  rw [R₁,Harm.ev_add,Harm.ev_sub,jac_eq,Harm.ev_mul,w_eq,Harm.ev_mul,s_eq]
  rfl
theorem R₂_eq (t : ℝ) (i : Fin 4) : (R₂ i).ev t = model.r2 t i := by
  rw [R₂,Harm.ev_add,jac_eq,Harm.ev_mul,mu_eq]
  change _ + model.μ * evalV S t i = _
  rw [S_eq]
  rfl
theorem R₃_eq (t : ℝ) (i : Fin 4) : (R₃ i).ev t = model.r3 t i := by
  rw [R₃,Harm.ev_add,jac_eq,Harm.ev_mul,nu_eq]
  change _ + model.ν * evalV W t i = _
  rw [W_eq]
  rfl

theorem col_eq (t : ℝ) (j i : Fin 4) : (col j i).ev t = model.core t j i := by
  fin_cases j
  · change (rhoI * (P i).dot).ev t = _
    rw [Harm.ev_mul,i_eq]
    rfl
  · rfl
  · exact congrFun (S_eq t) i
  · exact congrFun (W_eq t) i

theorem approx_eq (t : ℝ) (i j : Fin 4) :
    (approx i j).ev t = row (model.L t i) (model.core t j) - (if i = j then 1 else 0) := by
  simp only [approx,Harm.ev_sub,Harm.ev_add,Harm.ev_mul,col_eq,row]
  split <;> simp [model,evalV]

theorem small_norm {x : Pt} {v : HV} {n d : ℕ} (h : ∀ i, (v i).small n d)
    (hd : 0 < d) {t : ℝ} (eq : ∀ i, (v i).ev t = x i) : ‖x‖ ≤ (n:ℝ)/d := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs,← eq]
  exact Harm.sound _ (h i) hd t

theorem model_valid : model.Valid target where
  wp := by norm_num [model,wNum,den]
  wu := by norm_num [model,wNum,den]
  rp := by norm_num [model,rhoNum,den]
  ru := by norm_num [model,rhoNum,den]
  sp := by norm_num [model,sigmaNum,den]
  su := by norm_num [model,sigmaNum,den]
  mp := by norm_num [model,muNum,den]
  mu := by norm_num [model,muNum,den]
  np := by norm_num [model,nuNum,den]
  nu := by norm_num [model,nuNum,den]
  pD := fun t => hasDerivAt_pi.mpr fun i => (P i).diff t
  vE := fun t => hasDerivAt_pi.mpr fun i => (V i).diff t
  dC := continuous_pi fun i => (P i).dot.cont
  eC := continuous_pi fun i => (V i).dot.cont
  pT := fun t => funext fun i => (P i).per t
  vT := fun t => funext fun i => (V i).per t
  positive := by
    intro t i
    have e := (abs_le.mp (Harm.sound _ (testP i) (by decide) t)).1
    norm_num only [Harm.ev_sub,Harm.ev_lit,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] at e
    change 1/10 ≤ (P i).ev t
    linarith
  Vb := fun t => by simpa using
    (small_norm testV (by decide) (x:=model.V t) (t:=t) (fun _ => rfl))
  Eb := fun t => by simpa using
    (small_norm (v:=fun i => (V i).dot) testD (by decide) (x:=model.E t) (t:=t) (fun _ => rfl))
  Sb := by simpa using (small_norm testS (by decide) (x:=model.S) (t:=0) (fun _ => rfl))
  Wb := by simpa using (small_norm testW (by decide) (x:=model.W) (t:=0) (fun _ => rfl))
  Lb := fun t i => by simpa using
    (small_norm (testL i) (by decide) (x:=model.L t i) (t:=t) (fun _ => rfl))
  left := fun t i j => by
    rw [← approx_eq]
    simpa using (Harm.sound _ (testA i j) (by decide) t)
  residual := fun t => by convert small_norm testR₀ (by decide) (R₀_eq t) using 1; norm_num
  radial := fun t => by convert small_norm testR₁ (by decide) (R₁_eq t) using 1; norm_num
  stableS := fun t => by convert small_norm testR₂ (by decide) (R₂_eq t) using 1; norm_num
  stableW := fun t => by convert small_norm testR₃ (by decide) (R₃_eq t) using 1; norm_num

end Seed
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


theorem by_coord {x : Pt} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h 0))).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact h i

theorem mag {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem row_bound {p : Pt} {c : ℝ} (h : ∀ i, |p i| ≤ c) (x : Pt) :
    |row p x| ≤ 4*c*‖x‖ := by
  have b (i : Fin 4) := mag (h i) (coord_le x i)
  unfold row
  apply ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (b 0) (b 1))) (b 2))) (b 3))).trans
  linarith

theorem row_sub (p x y : Pt) : row p (x-y) = row p x - row p y := by
  simp only [row,Pi.sub_apply]
  ring

theorem row_error (p : Pt) (A : Fin 4 → Pt) (x : Pt) (i : Fin 4) :
    row p (blend A x) - x i =
    row (fun j => row p (A j) - (if i = j then 1 else 0)) x := by
  fin_cases i <;> simp [row,blend] <;> ring

def clip (x : ℝ) : ℝ := min 1 (max (-1) x)
theorem clip_bound (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
theorem clip_eq {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  rw [clip,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

namespace Frame
variable {a : Frame} {N : ℝ}
def η : ℝ := 1/10^14
def δ (a : Frame) : ℝ := a.σ*η
def γ (a : Frame) : ℝ := a.δ*a.σ

/-- Linear map from normalized angular, radial and stable velocities to the
    scaled physical coordinates. Clipping is inactive on the unit cube. -/
def mat (a : Frame) (t : ℝ) (u : Pt) : Pt →ₗ[ℝ] Pt where
  toFun := fun x i => blend (a.core t) x i + a.δ/a.r * clip (u 1) * a.E t i * x 0
  map_add' x y := by funext i; simp [blend]; ring
  map_smul' c x := by funext i; simp [blend]; ring

theorem mat_eval (a : Frame) (t : ℝ) (u x : Pt) (i : Fin 4) :
    a.mat t u x i = blend (a.core t) x i + a.δ/a.r * clip (u 1) * a.E t i * x 0 := rfl

namespace Valid
variable (h : a.Valid N)
include h

theorem ωpos : 0 < a.w := zero_lt_one.trans_le h.wp
theorem rpos : 0 < a.r := lt_of_lt_of_le (by norm_num) h.rp
theorem σpos : 0 < a.σ := lt_of_lt_of_le (by norm_num) h.sp
theorem δpos : 0 < a.δ := mul_pos h.σpos (by norm_num [η])
theorem γpos : 0 < a.γ := mul_pos h.δpos h.σpos
theorem σle : a.σ ≤ 1 := h.su.trans (by norm_num)
theorem δle : a.δ ≤ 1/10^14 := by
  unfold δ η
  exact mul_le_of_le_one_left (by norm_num) h.σle

theorem ratio : a.δ/a.r ≤ 1/10^6 := by
  rw [div_le_iff₀ h.rpos]
  unfold δ η
  linarith only [h.su,h.rp]

theorem γratio : a.γ/a.r ≤ 1 := by
  rw [γ,mul_comm, mul_div_assoc]
  exact (mul_le_of_le_one_left (div_pos h.δpos h.rpos).le h.σle).trans
    (h.ratio.trans (by norm_num))

theorem base_bound (t : ℝ) (x : Pt) : ‖x‖ ≤ 34*‖blend (a.core t) x‖ := by
  let y := blend (a.core t) x
  have b : ‖x‖ ≤ 4*8*‖y‖ + 4*(1/100)*‖x‖ := by
    apply by_coord
    intro i
    have e := row_bound (p:=fun j => row (a.L t i) (a.core t j) - if i=j then 1 else 0)
      (h.left t i) x
    rw [← row_error] at e
    have d := row_bound (p:=a.L t i) (fun j => (coord_le _ j).trans (h.Lb t i)) y
    change |row (a.L t i) y - x i| ≤ _ at e
    exact (by
      have m := (abs_sub (row (a.L t i) y) (row (a.L t i) y - x i)).trans (add_le_add d e)
      rw [sub_sub_cancel] at m
      exact m)
  change ‖x‖ ≤ 34*‖y‖
  linarith only [b,norm_nonneg y]

theorem mat_bound (t : ℝ) (u x : Pt) : ‖x‖ ≤ 35 * ‖a.mat t u x‖ := by
  have err : ‖a.mat t u x - blend (a.core t) x‖ ≤ 1/10^6*1*6*‖x‖ := by
    apply by_coord
    intro i
    rw [Pi.sub_apply,mat_eval,add_sub_cancel_left]
    exact mag (mag (mag (by rw [abs_of_pos (div_pos h.δpos h.rpos)]; exact h.ratio)
      (clip_bound _)) ((coord_le _ i).trans (h.Eb t))) (coord_le x 0)
  rw [norm_sub_rev] at err
  have b := h.base_bound t x
  have m := norm_le_norm_sub_add (blend (a.core t) x) (a.mat t u x)
  linarith only [b,err,m,norm_nonneg (a.mat t u x)]

theorem mat_inj (t : ℝ) (u : Pt) : Function.Injective (a.mat t u) := by
  intro x y he
  have b := h.mat_bound t u (x-y)
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

theorem mat_onto (t : ℝ) (u : Pt) : Function.Surjective (a.mat t u) :=
  LinearMap.injective_iff_surjective.mp (h.mat_inj t u)

def inv (h : a.Valid N) (t : ℝ) (u z : Pt) := (h.mat_onto t u z).choose

theorem solve (t : ℝ) (u z : Pt) : a.mat t u (h.inv t u z) = z :=
  (h.mat_onto t u z).choose_spec
theorem undo (t : ℝ) (u x : Pt) : h.inv t u (a.mat t u x) = x :=
  h.mat_inj _ _ (h.solve _ _ _)

theorem inv_bound (t : ℝ) (u z x : Pt) :
    ‖h.inv t u z - x‖ ≤ 35 * ‖z - a.mat t u x‖ := by
  have b := h.mat_bound t u (h.inv t u z - x)
  rwa [map_sub,h.solve] at b
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


theorem quad_lip {x y : Pt} (hx : ‖x‖ ≤ 8) (hy : ‖y‖ ≤ 8) :
    ‖quad x - quad y‖ ≤ 244 * ‖x-y‖ := by
  have b := rhs_lip 0 (by norm_num : (1:ℝ) ≤ 8) hx hy
  have c := rhs_lip 0 (by norm_num : (1:ℝ) ≤ 8)
    (show ‖-x‖ ≤ 8 by rwa [norm_neg]) (show ‖-y‖ ≤ 8 by rwa [norm_neg])
  rw [neg_sub_neg,norm_sub_rev y x] at c
  have e : quad x - quad y = (1/2:ℝ) •
      ((rhs 0 x - rhs 0 y) + (rhs 0 (-x) - rhs 0 (-y))) := by
    funext i
    fin_cases i <;> simp [quad,rhs,kon] <;> ring
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b c))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans
  linarith

theorem scalar_step {v x y : Pt} {c : ℝ} (hv : ‖v‖ ≤ c) (i : Fin 4) :
    ‖x i • v - y i • v‖ ≤ c * ‖x-y‖ := by
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul hv (coord_le (x-y) i) (abs_nonneg _) ((norm_nonneg _).trans hv)

theorem sum3_step (a b c d e f : Pt) :
    ‖(a+b+c) - (d+e+f)‖ ≤ ‖a-d‖ + ‖b-e‖ + ‖c-f‖ := by
  rw [show (a+b+c) - (d+e+f) = a-d+(b-e)+(c-f) by abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

namespace Frame
variable {a : Frame} {N : ℝ}

def bend (a : Frame) (t : ℝ) (u : Pt) :=
  u 1 • a.V t + u 2 • (a.σ • a.S) + u 3 • (a.σ • a.W)
def chart (a : Frame) (t : ℝ) (u : Pt) := a.P t + a.δ • a.bend t u

def rem (a : Frame) (N t : ℝ) (u : Pt) :=
  a.γ⁻¹ • a.r0 N t + (u 1 • (a.σ⁻¹ • a.r1 t) + u 2 • a.r2 t + u 3 • a.r3 t) +
  η • quad (a.bend t u)

namespace Valid
variable (h : a.Valid N)
include h

theorem bend_lip (t : ℝ) (x y : Pt) :
    ‖a.bend t x - a.bend t y‖ ≤ 8*‖x-y‖ := by
  have small {v : Pt} (hv : ‖v‖ ≤ 1) : ‖a.σ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.σpos]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.σle).trans hv
  unfold bend
  apply ((sum3_step _ _ _ _ _ _).trans (add_le_add
    (add_le_add (scalar_step (h.Vb t) 1) (scalar_step (small h.Sb) 2))
    (scalar_step (small h.Wb) 3))).trans
  linarith

theorem bend_bound (t : ℝ) {x : Pt} (hx : ‖x‖ ≤ 1) : ‖a.bend t x‖ ≤ 8 := by
  have b := h.bend_lip t x 0
  rw [show a.bend t 0 = 0 by simp [bend],sub_zero,sub_zero] at b
  linarith

theorem pos_chart (t : ℝ) {x : Pt} (hx : ‖x‖ ≤ 1) (i : Fin 4) : 0 < a.chart t x i := by
  have b := mag (a:=1/10^14) (x:=a.δ) (by rw [abs_of_pos h.δpos]; exact h.δle)
    ((coord_le _ i).trans (h.bend_bound t hx))
  change 0 < a.P t i + a.δ*a.bend t x i
  linarith only [(abs_le.mp b).1,h.positive t i]

theorem rad_small (t : ℝ) : ‖a.σ⁻¹ • a.r1 t‖ ≤ 1/10^8 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.σpos),inv_mul_le_iff₀ h.σpos]
  linarith only [h.sp,h.radial t]

theorem rem_lip (t : ℝ) {x y : Pt} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖a.rem N t x - a.rem N t y‖ ≤ 51/10^5*‖x-y‖ := by
  have b := quad_lip (h.bend_bound t hx) (h.bend_bound t hy)
  unfold rem
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num [η] : 0 < η)]
  apply (add_le_add ((sum3_step _ _ _ _ _ _).trans (add_le_add (add_le_add
    (scalar_step (h.rad_small t) 1) (scalar_step (h.stableS t) 2))
    (scalar_step (h.stableW t) 3))) (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left (h.bend_lip t x y) (by norm_num))) (by norm_num [η]))).trans
  unfold η
  linarith only [norm_nonneg (x-y)]

theorem rem_bound (t : ℝ) {x : Pt} (hx : ‖x‖ ≤ 1) : ‖a.rem N t x‖ ≤ 52/10^5 := by
  have base : ‖a.rem N t 0‖ ≤ 1/10^8 := by
    have e : quad 0 = 0 := by funext i; fin_cases i <;> simp [quad]
    rw [show a.rem N t 0 = a.γ⁻¹ • a.r0 N t by simp [rem,bend,e],
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.γpos),inv_mul_le_iff₀ h.γpos]
    have g : (1/10^23:ℝ) * (1/10^14) * (1/10^23) ≤ a.γ :=
      mul_le_mul (mul_le_mul_of_nonneg_right h.sp (by norm_num [η])) h.sp (by norm_num) h.δpos.le
    linarith only [h.residual t,g]
  have b := h.rem_lip t hx (y:=0) (by simp)
  rw [sub_zero] at b
  linarith only [b,base,hx,norm_le_norm_sub_add (a.rem N t x) (a.rem N t 0)]

def corr (h : a.Valid N) (t : ℝ) (u : Pt) := h.inv t u (a.rem N t u)

theorem corr_eq (t : ℝ) (u : Pt) : a.mat t u (h.corr t u) = a.rem N t u :=
  h.solve t u _

theorem corr_bound (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) : ‖h.corr t u‖ ≤ 1/50 := by
  have b := h.mat_bound t u (h.corr t u)
  rw [h.corr_eq] at b
  linarith only [b,h.rem_bound t hu]

theorem corr_lip (t : ℝ) {x y : Pt} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖h.corr t x - h.corr t y‖ ≤ 1/50 * ‖x-y‖ := by
  have e : ‖a.mat t y (h.corr t y) - a.mat t x (h.corr t y)‖ ≤
      1/10^6 * ‖x-y‖ * 6 * (1/50) := by
    apply by_coord
    intro i
    rw [Pi.sub_apply,mat_eval,mat_eval,add_sub_add_left_eq_sub,
      clip_eq ((coord_le _ 1).trans hx),clip_eq ((coord_le _ 1).trans hy),
      ← sub_mul,← sub_mul,← mul_sub]
    have d : |y 1-x 1| ≤ ‖x-y‖ := by rw [abs_sub_comm]; exact coord_le (x-y) 1
    exact mag (mag (mag (by rw [abs_of_pos (div_pos h.δpos h.rpos)]; exact h.ratio)
      d) ((coord_le _ i).trans (h.Eb t))) ((coord_le _ 0).trans (h.corr_bound t hy))
  rw [h.corr_eq] at e
  have b := h.inv_bound t x (a.rem N t x) (h.corr t y)
  have tri := dist_triangle (a.rem N t x) (a.rem N t y) (a.mat t x (h.corr t y))
  simp only [dist_eq_norm] at tri
  have f := tri.trans
    (add_le_add (h.rem_lip t hx hy) e)
  unfold corr at *
  linarith only [b,f,norm_nonneg (x-y)]
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section

namespace Frame

variable {a : Frame} {N : ℝ}

theorem flow_cont (N : ℝ) : Continuous (flow N) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [flow,kon] <;> fun_prop

theorem jac_cont : Continuous (fun z : Pt × Pt => jac z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [jac,kon] <;> fun_prop

theorem quad_cont : Continuous quad := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [quad,kon] <;> fun_prop

namespace Valid
variable (h : a.Valid N)
include h

theorem pC : Continuous a.P := continuous_iff_continuousAt.mpr fun t => (h.pD t).continuousAt
theorem vC : Continuous a.V := continuous_iff_continuousAt.mpr fun t => (h.vE t).continuousAt

theorem core_cont (i : Fin 4) : Continuous (fun t => a.core t i) := by
  fin_cases i
  · exact continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp h.dC)
  · exact h.vC
  · exact continuous_const
  · exact continuous_const

theorem mat_cont (x : Pt) :
    Continuous (fun z : ℝ × Pt => a.mat z.1 z.2 x) := by
  have c (i j : Fin 4) : Continuous (fun z : ℝ × Pt => a.core z.1 i j) :=
    ((continuous_apply j).comp (h.core_cont i)).comp continuous_fst
  have e (i : Fin 4) : Continuous (fun z : ℝ × Pt => a.E z.1 i) :=
    ((continuous_apply i).comp h.eC).comp continuous_fst
  apply continuous_pi
  intro i
  simp only [mat_eval,blend,clip]
  fun_prop

theorem bend_cont : Continuous (fun z : ℝ × Pt => a.bend z.1 z.2) := by
  have v := h.vC
  unfold bend
  fun_prop

theorem chart_cont : Continuous (fun z : ℝ × Pt => a.chart z.1 z.2) :=
  (h.pC.comp continuous_fst).add ((continuous_const (y:=a.δ)).smul h.bend_cont)

theorem inv_cont {X : Type*} [TopologicalSpace X] {t : X → ℝ} {u z : X → Pt}
    (ct : Continuous t) (cu : Continuous u) (cz : Continuous z) :
    Continuous (fun x => h.inv (t x) (u x) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro y
  let p := h.inv (t y) (u y) (z y)
  have c : Continuous (fun x => (35:ℝ) * ‖z x - a.mat (t x) (u x) p‖) :=
    continuous_const.mul (cz.sub ((h.mat_cont p).comp (ct.prodMk cu))).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun x => norm_nonneg _) (fun x => h.inv_bound (t x) (u x) (z x) p)
  have e := c.tendsto y
  simpa only [p,h.solve,sub_self,norm_zero,mul_zero] using e

theorem rem_cont : Continuous (fun z : ℝ × Pt => a.rem N z.1 z.2) := by
  have a0 : Continuous (a.r0 N) := by
    exact continuous_pi fun i => ((continuous_apply i).comp ((flow_cont N).comp h.pC)).sub
      (continuous_const.mul ((continuous_apply i).comp h.dC))
  have a1 : Continuous a.r1 := by
    exact continuous_pi fun i => (((continuous_apply i).comp
      (jac_cont.comp (h.pC.prodMk h.vC))).sub
      (continuous_const.mul ((continuous_apply i).comp h.eC))).add
      (continuous_const.mul ((continuous_apply i).comp h.vC))
  have a2 : Continuous a.r2 := by
    exact continuous_pi fun i => ((continuous_apply i).comp
      (jac_cont.comp (h.pC.prodMk (continuous_const (y:=a.S))))).add continuous_const
  have a3 : Continuous a.r3 := by
    exact continuous_pi fun i => ((continuous_apply i).comp
      (jac_cont.comp (h.pC.prodMk (continuous_const (y:=a.W))))).add continuous_const
  have q : Continuous (fun z : ℝ × Pt => quad (a.bend z.1 z.2)) := quad_cont.comp h.bend_cont
  unfold rem
  fun_prop

theorem corr_cont : Continuous (fun z : ℝ × Pt => h.corr z.1 z.2) :=
  h.inv_cont continuous_fst continuous_snd h.rem_cont
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


/-- A forced diagonal system, parametrized by angle.
    The unused zeroth coordinate is held at zero. -/
structure Damping where
  rate : Pt
  err : ℝ → Pt → Pt
  low : ℝ
  pos : 0 < low
  lower : ∀ i, 4*low ≤ rate i
  upper : ∀ i, rate i ≤ 12
  zero : ∀ s u, err s u 0 = 0
  cont : Continuous (fun z : ℝ × Pt => err z.1 z.2)
  small : ∀ s u, ‖u‖ ≤ 1 → ∀ i, |err s u i| ≤ 1/4
  lip : ∀ s u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ i, |err s u i - err s v i| ≤ 1/4*‖u-v‖

def Damping.law (d : Damping) (t : ℝ) (u : Pt) : Pt :=
  fun i => d.rate i * (d.err t u i - u i)

namespace Frame
variable {a : Frame} {N : ℝ}

def loss (a : Frame) : Pt := ![a.σ,a.σ,a.μ,a.ν]
def weight (a : Frame) : Pt := ![0,1,a.μ⁻¹,a.ν⁻¹]

namespace Valid
variable (h : a.Valid N)
include h

theorem k_bounds (i : Fin 4) : a.σ ≤ a.loss i ∧ a.loss i ≤ 12 := by
  fin_cases i
  · exact ⟨le_rfl,h.σle.trans (by norm_num)⟩
  · exact ⟨le_rfl,h.σle.trans (by norm_num)⟩
  · exact ⟨h.σle.trans h.mp,h.mu⟩
  · exact ⟨h.σle.trans h.np,h.nu⟩

theorem wt (i : Fin 4) : |a.weight i| ≤ 1 := by
  fin_cases i <;> simp [weight]
  · exact inv_le_one_of_one_le₀ (h.mp.trans (le_abs_self _))
  · exact inv_le_one_of_one_le₀ (h.np.trans (le_abs_self _))

def adjust (h : a.Valid N) (t : ℝ) (u : Pt) : ℝ := a.γ/a.r * h.corr t u 0
def speed (h : a.Valid N) (t : ℝ) (u : Pt) : ℝ := max (1/2) (a.w+h.adjust t u)

def error (h : a.Valid N) (t : ℝ) (u : Pt) : Pt := fun i =>
  if i=0 then 0 else
    (a.w * a.weight i * h.corr t u i + h.adjust t u * u i) / h.speed t u

theorem rate_low (i : Fin 4) : 4*(a.σ/8) ≤ a.loss i / a.w := by
  rw [le_div_iff₀ h.ωpos]
  nlinarith only [(h.k_bounds i).1,mul_le_mul_of_nonneg_left h.wu h.σpos.le]

theorem rate_high (i : Fin 4) : a.loss i / a.w ≤ 12 := by
  rw [div_le_iff₀ h.ωpos]
  linarith only [h.wp,(h.k_bounds i).2]

theorem adjust_bound (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) : |h.adjust t u| ≤ 1/50 := by
  rw [adjust,abs_mul,abs_of_pos (div_pos h.γpos h.rpos)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.γratio).trans
    ((coord_le _ 0).trans (h.corr_bound t hu))

theorem adjust_lip (t : ℝ) {x y : Pt} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |h.adjust t x - h.adjust t y| ≤ 1/50 * ‖x-y‖ := by
  rw [adjust,adjust,← mul_sub,abs_mul,abs_of_pos (div_pos h.γpos h.rpos)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.γratio).trans
    ((coord_le (h.corr t x - h.corr t y) 0).trans (h.corr_lip t hx hy))

theorem speed_eq (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) : h.speed t u = a.w+h.adjust t u :=
  max_eq_right (by linarith only [h.wp,(abs_le.mp (h.adjust_bound t hu)).1])

theorem speed_lo (t : ℝ) (u : Pt) : 1/2 ≤ h.speed t u := le_max_left _ _
theorem speed_p (t : ℝ) (u : Pt) : 0 < h.speed t u :=
  lt_of_lt_of_le (by norm_num) (h.speed_lo _ _)
theorem speed_hi (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) : h.speed t u ≤ 3 := by
  rw [h.speed_eq t hu]
  linarith only [h.wu,(abs_le.mp (h.adjust_bound t hu)).2]

theorem adjust_cont : Continuous (fun z : ℝ × Pt => h.adjust z.1 z.2) :=
  continuous_const.mul ((continuous_apply _).comp h.corr_cont)

theorem speed_cont : Continuous (fun z : ℝ × Pt => h.speed z.1 z.2) :=
  continuous_const.max (continuous_const.add h.adjust_cont)

theorem error_cont : Continuous (fun z : ℝ × Pt => h.error z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [error]
  split
  · exact continuous_const
  · exact ((continuous_const.mul ((continuous_apply _).comp h.corr_cont)).add
      (h.adjust_cont.mul ((continuous_apply _).comp continuous_snd))).div h.speed_cont
      (fun z => (h.speed_p z.1 z.2).ne')

theorem error_eq (t : ℝ) (u : Pt) (i : Fin 4) (hi : i ≠ 0) :
    h.speed t u * h.error t u i = a.w*a.weight i*h.corr t u i + h.adjust t u*u i := by
  rw [error,if_neg hi,mul_div_cancel₀ _ (h.speed_p _ _).ne']

theorem error_bound (t : ℝ) (u : Pt) (hu : ‖u‖ ≤ 1) (i : Fin 4) :
    |h.error t u i| ≤ 1/4 := by
  by_cases hi : i = 0
  · subst i; norm_num [error]
  have z := (abs_add_le _ _).trans (add_le_add
    (mag (mag (show |a.w| ≤ 2 by rw [abs_of_pos h.ωpos]; exact h.wu) (h.wt i))
      ((coord_le _ i).trans (h.corr_bound t hu)))
    (mag (h.adjust_bound t hu) ((coord_le _ i).trans hu)))
  rw [← h.error_eq t u i hi,abs_mul,abs_of_pos (h.speed_p _ _)] at z
  linarith only [z,mul_le_mul_of_nonneg_right (h.speed_lo t u) (abs_nonneg (h.error t u i))]

theorem error_lip (t : ℝ) (x y : Pt) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (i : Fin 4) :
    |h.error t x i - h.error t y i| ≤ 1/4*‖x-y‖ := by
  by_cases hi : i = 0
  · subst i; simp [error]
  have e : h.speed t x * (h.error t x i - h.error t y i) =
      a.w * a.weight i * (h.corr t x i - h.corr t y i) + h.adjust t x * (x i - y i) +
      (h.adjust t x - h.adjust t y) * (y i - h.error t y i) := by
    have f := h.error_eq t y i hi
    rw [h.speed_eq t hy] at f
    rw [mul_sub,h.error_eq t x i hi,h.speed_eq t hx]
    linear_combination -f
  have z := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (mag (mag (show |a.w| ≤ 2 by rw [abs_of_pos h.ωpos]; exact h.wu) (h.wt i))
      ((coord_le (h.corr t x - h.corr t y) i).trans (h.corr_lip t hx hy)))
    (mag (h.adjust_bound t hx) (coord_le (x-y) i))))
    (mag (h.adjust_lip t hx hy) ((abs_sub _ _).trans (add_le_add
      ((coord_le _ i).trans hy) (h.error_bound t y hy i)))))
  simp only [Pi.sub_apply] at z
  rw [← e,abs_mul,abs_of_pos (h.speed_p _ _)] at z
  linarith only [z,norm_nonneg (x-y),mul_le_mul_of_nonneg_right
    (h.speed_lo t x) (abs_nonneg (h.error t x i - h.error t y i))]

def system (h : a.Valid N) : Damping where
  rate := fun i => a.loss i / a.w
  err := h.error
  low := a.σ/8
  pos := div_pos h.σpos (by norm_num)
  lower := h.rate_low
  upper := h.rate_high
  zero := fun _ _ => by simp [error]
  cont := h.error_cont
  small := h.error_bound
  lip := h.error_lip
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


def turn := 2*Real.pi
theorem turn_pos : 0 < turn := Real.two_pi_pos
theorem turn_low : 4 ≤ turn := by unfold turn; linarith [Real.two_le_pi]
theorem turn_high : turn ≤ 8 := by unfold turn; linarith [Real.pi_le_four]

def face : Set Pt := {u | u 0 = 0 ∧ ‖u‖ ≤ 1}
theorem face_compact : IsCompact face := by
  apply (isCompact_Icc (a:=fun _ : Fin 4 => (-1:ℝ)) (b:=fun _ => 1)).of_isClosed_subset
  · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    exact ⟨fun i => (abs_le.mp ((coord_le x i).trans hx.2)).1,
      fun i => (abs_le.mp ((coord_le x i).trans hx.2)).2⟩
theorem face_zero : (0:Pt) ∈ face := ⟨rfl,by simp⟩

def clear (x : Pt) : Pt := fun i => if i=0 then 0 else x i
theorem clear_eq {x : Pt} (h : x 0 = 0) : clear x = x := by
  funext i; by_cases e : i = 0 <;> simp [clear,e,h]
theorem clear_cont : Continuous clear := by
  apply continuous_pi
  intro i
  by_cases hi : i=0
  · simp [clear,hi,continuous_const]
  · simp only [clear,if_neg hi]; exact continuous_apply _

theorem growth {f f' : ℝ → ℝ} {a b T : ℝ} (p : 0 ≤ T)
    (diff : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Ici 0) t)
    (bound : ∀ t ∈ Icc 0 T, a ≤ f' t ∧ f' t ≤ b) :
    f 0 + a*T ≤ f T ∧ f T ≤ f 0 + b*T := by
  have monotone {g g' : ℝ → ℝ}
      (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Ici 0) t)
      (z : ∀ t ∈ Icc 0 T, 0 ≤ g' t) : g 0 ≤ g T := by
    have m := monotoneOn_of_hasDerivWithinAt_nonneg (f':=g') (convex_Icc 0 T)
      (fun t ht => ((d t ht).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).mono (interior_subset.trans Icc_subset_Ici_self))
      (fun t ht => z t (interior_subset ht))
    exact m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
  have l := monotone (g:=fun t => f t-a*t) (g':=fun t => f' t-a*1)
    (fun t ht => (diff t ht).sub (((hasDerivAt_id' t).const_mul a).hasDerivWithinAt))
    (fun t ht => by linarith only [(bound t ht).1])
  have u := monotone (g:=fun t => b*t-f t) (g':=fun t => b*1-f' t)
    (fun t ht => (((hasDerivAt_id' t).const_mul b).hasDerivWithinAt).sub (diff t ht))
    (fun t ht => by linarith only [(bound t ht).2])
  constructor <;> linarith

namespace Damping
variable (d : Damping)

theorem rate_pos (i : Fin 4) : 0 < d.rate i :=
  lt_of_lt_of_le (mul_pos (by norm_num) d.pos) (d.lower i)

theorem law_cont : Continuous (fun z : ℝ × Pt => d.law z.1 z.2) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul (((continuous_apply _).comp d.cont).sub
    ((continuous_apply _).comp continuous_snd))

def drift (d : Damping) (x : Pt) : Pt :=
  fun i => if i=0 then min 1 (10-x 0) else d.law (x 0) (clear x) i

theorem drift_cont : Continuous d.drift := by
  apply continuous_pi
  intro i
  simp only [drift]
  split
  · fun_prop
  · exact (continuous_apply i).comp (d.law_cont.comp ((continuous_apply 0).prodMk clear_cont))

def slab : Set Pt := {x | x 0 ∈ Icc (0:ℝ) 10 ∧ ‖clear x‖ ≤ 1}
theorem slab_compact : IsCompact slab := by
  apply (isCompact_Icc (a:=fun _ : Fin 4 => (-1:ℝ)) (b:=fun _ => 10)).of_isClosed_subset
  · exact (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_le clear_cont.norm continuous_const)
  · intro x hx
    have f (i : Fin 4) : -1 ≤ x i ∧ x i ≤ 10 := by
      by_cases hi : i = 0
      · subst i; exact ⟨le_trans (by norm_num) hx.1.1,hx.1.2⟩
      have m := abs_le.mp ((coord_le (clear x) i).trans hx.2)
      simp only [clear,if_neg hi] at m
      exact ⟨m.1,m.2.trans (by norm_num)⟩
    exact ⟨fun i => (f i).1,fun i => (f i).2⟩

theorem inward (t : ℝ) (u : Pt) (hu : ‖u‖ ≤ 1) (i : Fin 4)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1/12)) : |u i + r * d.law t u i| ≤ 1 := by
  have l := mul_nonneg hr.1 (d.rate_pos i).le
  have b : r * d.rate i ≤ 1 := by
    exact (mul_le_mul hr.2 (d.upper i) (d.rate_pos i).le (by norm_num)).trans (by norm_num)
  rw [law,show u i + r * (d.rate i * (d.err t u i-u i)) =
    (1-r*d.rate i)*u i + r*d.rate i*d.err t u i by ring]
  apply ((abs_add_le _ _).trans (add_le_add
    (mag (abs_of_nonneg (sub_nonneg.mpr b)).le ((coord_le u i).trans hu))
    (mag (abs_of_nonneg l).le (d.small t u hu i)))).trans
  linarith only [l]

theorem step (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/12)) (x : Pt) (hx : x ∈ slab) :
    x + r • d.drift x ∈ slab := by
  constructor
  · change x 0 + r * min 1 (10-x 0) ∈ Icc 0 10
    have k : 0 ≤ min 1 (10-x 0) := le_min zero_le_one (sub_nonneg.mpr hx.1.2)
    exact ⟨add_nonneg hx.1.1 (mul_nonneg hr.1 k),
      add_le_of_le_sub_left (le_trans (mul_le_of_le_one_left k (hr.2.trans (by norm_num)))
        (min_le_right _ _))⟩
  apply by_coord
  intro i
  by_cases hi : i=0
  · simp [clear,hi]
  · simpa only [clear,if_neg hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,drift] using
      d.inward (x 0) (clear x) hx.2 i hr

structure Track (d : Damping) (x : ℝ → Pt) : Prop where
  ok : ∀ t ∈ Icc 0 turn, x t ∈ face
  diff : ∀ t ∈ Icc 0 turn, HasDerivWithinAt x (d.law t (x t)) (Ici 0) t

theorem track_exists {u : Pt} (hu : u ∈ face) : ∃ x, x 0 = u ∧ d.Track x := by
  have init : u ∈ slab := ⟨by rw [hu.1]; norm_num,by rw [clear_eq hu.1]; exact hu.2⟩
  obtain ⟨y,hy,dy⟩ := Euler.exists_path d.drift_cont slab_compact init (by norm_num) d.step
  have d0 (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => y s 0)
      (min 1 (10-y t 0)) (Ici 0) t := hasDerivWithinAt_pi.mp (dy t ht).2 0
  have upper (t : ℝ) (ht : 0 ≤ t) : y t 0 ≤ t := by
    have b := (growth (a:=0) (b:=1) ht (fun s hs => d0 s hs.1)
      (fun s hs => ⟨le_min zero_le_one (sub_nonneg.mpr (dy s hs.1).1.1.2),min_le_left _ _⟩)).2
    simpa [hy,hu.1] using b
  have time (t : ℝ) (ht : t ∈ Icc 0 turn) : y t 0 = t := by
    have b := (growth (a:=1) (b:=1) ht.1 (fun s hs => d0 s hs.1)
      (fun s hs => ⟨le_min le_rfl (by linarith only [upper s hs.1,hs.2,ht.2,turn_high]),
        min_le_left _ _⟩)).1
    exact le_antisymm (upper t ht.1) (by simpa [hy,hu.1] using b)
  refine ⟨fun s => clear (y s),by dsimp only; rw [hy,clear_eq hu.1],⟨fun t ht =>
    ⟨by simp [clear],(dy t ht.1).1.2⟩,?_⟩⟩
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simp [clear,law,d.zero,hasDerivWithinAt_const]
  · have m := hasDerivWithinAt_pi.mp (dy t ht.1).2 i
    simp only [drift,if_neg hi,time t ht] at m
    simpa only [clear,if_neg hi] using m
end Damping
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


theorem achieves (x : Pt) : ∃ i : Fin 4, ∃ k : ℝ, |k|=1 ∧ k*x i = ‖x‖ := by
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun j => |x j|) Finset.univ_nonempty
  have e : |x i| = ‖x‖ := le_antisymm (coord_le x i) (by_coord (fun j => best j (Finset.mem_univ _)))
  rcases le_total 0 (x i) with h|h
  · exact ⟨i,1,by norm_num,by rw [one_mul,← e,abs_of_nonneg h]⟩
  · exact ⟨i,-1,by norm_num,by rw [neg_one_mul,← e,abs_of_nonpos h]⟩

theorem maximal_deriv {x : ℝ → Pt} {t c : ℝ} {v : Pt}
    (p : 0 < t) (hd : HasDerivWithinAt x v (Ici 0) t)
    (peak : ∀ s ∈ Icc 0 t, Real.exp (c*s) * ‖x s‖ ≤ Real.exp (c*t) * ‖x t‖) :
    ∃ i : Fin 4, ∃ k : ℝ, |k|=1 ∧ k*x t i = ‖x t‖ ∧ 0 ≤ c*‖x t‖ + k*v i := by
  obtain ⟨i,k,hk,e⟩ := achieves (x t)
  have f := (hasDerivAt_pi.mp (hd.hasDerivAt (Ici_mem_nhds p)) i).const_mul k
  have d := (((hasDerivAt_id' t).const_mul c).exp).fun_mul f
  have b := left_sign (s:=0) p (fun s hs => by
    change Real.exp (c*s) * (k*x s i) ≤ Real.exp (c*t) * (k*x t i)
    rw [e]
    have m : k*x s i ≤ ‖x s‖ := by
      apply (le_abs_self _).trans
      rw [abs_mul,hk,one_mul]
      exact coord_le _ _
    exact (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le).trans (peak s hs)) d
  refine ⟨i,k,hk,e,?_⟩
  apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (c*t))
  rw [← e]
  convert b using 1 <;> first | rfl | ring

namespace Damping
variable {d : Damping} {x y : ℝ → Pt}

theorem Track.cont (a : d.Track x) : ContinuousOn x (Icc 0 turn) :=
  fun t ht => ((a.diff t ht).mono Icc_subset_Ici_self).continuousWithinAt

theorem Track.shrink (a : d.Track x) (b : d.Track y) {T : ℝ} (ht : T ∈ Icc 0 turn) :
    Real.exp (d.low*T) * ‖x T-y T‖ ≤ ‖x 0-y 0‖ := by
  let z := fun s => x s-y s
  let f := fun s => Real.exp (d.low*s) * ‖z s‖
  have sub : Icc (0:ℝ) T ⊆ Icc 0 turn := Icc_subset_Icc_right ht.2
  have cont : ContinuousOn f (Icc 0 T) :=
    (continuous_const.mul continuous_id).rexp.continuousOn.mul
      (((a.cont.sub b.cont).mono sub).norm)
  obtain ⟨t,mt,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) cont
  apply (top (right_mem_Icc.mpr ht.1)).trans
  rcases mt.1.eq_or_lt with e|p
  · subst t
    simp [f,z]
  have ok := sub mt
  have dv := (a.diff t ok).sub (b.diff t ok)
  obtain ⟨i,k,hk,e,h⟩ := maximal_deriv (x:=z) (c:=d.low) p dv
    (fun s hs => top (Icc_subset_Icc_right mt.2 hs))
  have small := mag hk.le (d.lip t _ _ (a.ok t ok).2 (b.ok t ok).2 i)
  have sv : k*(d.err t (x t) i - d.err t (y t) i) ≤ 1/4*‖z t‖ :=
    (le_abs_self _).trans (by rw [one_mul] at small; exact small)
  have j : k * (d.law t (x t)-d.law t (y t)) i =
      d.rate i * (k*(d.err t (x t) i - d.err t (y t) i) - ‖z t‖) := by
    rw [← e]
    simp only [law,z,Pi.sub_apply]
    ring
  rw [j] at h
  have zero : ‖z t‖ = 0 := by
    by_contra ne
    have nz := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ne)
    linarith only [h,mul_le_mul_of_nonneg_left sv (d.rate_pos i).le,
      mul_le_mul_of_nonneg_right (d.lower i) nz.le,mul_pos d.pos nz]
  rw [show f t = Real.exp (d.low*t)*‖z t‖ from rfl,zero,mul_zero]
  exact norm_nonneg _

theorem Track.inside (a : d.Track x) (hit : x turn = x 0) : ‖x 0‖ ≤ 1/4 := by
  obtain ⟨m,hm,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr turn_pos.le) a.cont.norm
  obtain ⟨t,mt,p,best⟩ : ∃ t ∈ Icc 0 turn, 0 < t ∧ ∀ s ∈ Icc 0 turn, ‖x s‖ ≤ ‖x t‖ := by
    rcases hm.1.eq_or_lt with e|p
    · subst m
      exact ⟨turn,right_mem_Icc.mpr turn_pos.le,turn_pos,fun s hs => by rw [hit]; exact top hs⟩
    · exact ⟨m,hm,p,fun s hs => top hs⟩
  obtain ⟨i,k,hk,e,h⟩ := maximal_deriv (x:=x) (c:=0) p (a.diff t mt)
    (fun s hs => by simpa using best s (Icc_subset_Icc_right mt.2 hs))
  have b := (le_abs_self _).trans (mag hk.le (d.small t _ (a.ok t mt).2 i))
  have f : k*d.law t (x t) i = d.rate i * (k*d.err t (x t) i - ‖x t‖) := by
    rw [← e,law]; ring
  rw [f,zero_mul,zero_add] at h
  have c := nonneg_of_mul_nonneg_right h (d.rate_pos i)
  exact (best 0 (left_mem_Icc.mpr turn_pos.le)).trans (by linarith only [b,c])

theorem Track.contraction (a : d.Track x) (b : d.Track y) :
    ‖x turn - y turn‖ ≤ Real.exp (-(d.low * turn)) * ‖x 0 - y 0‖ := by
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact a.shrink b (right_mem_Icc.mpr turn_pos.le)
end Damping
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section

namespace Damping
variable (d : Damping)

def k : ℝ := Real.exp (-(d.low * turn))
theorem k_pos : 0 < d.k := Real.exp_pos _
theorem k_lt : d.k < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos d.pos turn_pos))

open Classical in
def path (u : Pt) : ℝ → Pt :=
  if hu : u ∈ face then (d.track_exists hu).choose else fun _ => 0
theorem path_start {u : Pt} (hu : u ∈ face) : d.path u 0 = u := by
  rw [path,dif_pos hu]
  exact (d.track_exists hu).choose_spec.1
theorem path_ok {u : Pt} (hu : u ∈ face) : d.Track (d.path u) := by
  rw [path,dif_pos hu]
  exact (d.track_exists hu).choose_spec.2

def ret (u : Pt) := d.path u turn
theorem maps : MapsTo d.ret face face :=
  fun _ hu => (d.path_ok hu).ok turn (right_mem_Icc.mpr turn_pos.le)

theorem contract {x y : Pt} (hx : x ∈ face) (hy : y ∈ face) :
    dist (d.ret x) (d.ret y) ≤ d.k * dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have e := (d.path_ok hx).contraction (d.path_ok hy)
  rwa [d.path_start hx,d.path_start hy] at e

theorem weak {x y : Pt} (hx : x ∈ face) (hy : y ∈ face) :
    dist (d.ret x) (d.ret y) ≤ dist x y :=
  (d.contract hx hy).trans (mul_le_of_le_one_left dist_nonneg d.k_lt.le)

theorem ret_cont : ContinuousOn d.ret face := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hp
  exact ⟨ε,hp,fun _ hy close => (d.weak hy hx).trans_lt close⟩

theorem fixed : ∃ p ∈ face, ‖p‖ ≤ 1/4 ∧ d.ret p = p ∧
    ∀ q ∈ face, d.ret q = q → q = p := by
  have sm {x y : Pt} (hx : x ∈ face) (hy : y ∈ face) (ne : x ≠ y) :
      dist (d.ret x) (d.ret y) < dist x y :=
    (d.contract hx hy).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr ne) d.k_lt)
  have c : ContinuousOn (fun u => dist u (d.ret u)) face :=
    by simpa only [dist_eq_norm,Pi.sub_apply,id_eq] using ((continuous_id (X:=Pt)).continuousOn.sub d.ret_cont).norm
  obtain ⟨p,hp,b⟩ := face_compact.exists_isMinOn ⟨_,face_zero⟩ c
  have hit : d.ret p = p := by
    by_contra ne
    exact (sm hp (d.maps hp) (Ne.symm ne)).not_ge (b (d.maps hp))
  have eq : d.path p turn = d.path p 0 := hit.trans (d.path_start hp).symm
  have ins := (d.path_ok hp).inside eq
  rw [d.path_start hp] at ins
  refine ⟨p,hp,ins,hit,?_⟩
  intro q hq e
  by_contra ne
  have k := sm hq hp ne
  rw [e,hit] at k
  exact lt_irrefl _ k

theorem iterate_mem {x : Pt} (hx : x ∈ face) (n : ℕ) : d.ret^[n] x ∈ face :=
  (d.maps.iterate n) hx

theorem iterate_bound {x p : Pt} (hx : x ∈ face) (hp : p ∈ face)
    (fix : d.ret p = p) (n : ℕ) :
    dist (d.ret^[n] x) p ≤ d.k^n * dist x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := d.contract (d.iterate_mem hx n) hp
    rw [fix] at e
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left ih d.k_pos.le)

theorem iterates {x p : Pt} (hx : x ∈ face) (hp : p ∈ face)
    (fix : d.ret p = p) :
    Tendsto (fun n : ℕ => d.ret^[n] x) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one d.k_pos.le d.k_lt).mul_const (dist x p)
  rw [zero_mul] at l
  exact squeeze_zero (fun _ => dist_nonneg) (d.iterate_bound hx hp fix) l
end Damping
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


/-- Recover physical time from a positive angular speed. This construction
    uses the compact Euler existence theorem a second time. -/
theorem clock {v : ℝ → ℝ} (cont : ContinuousOn v (Icc 0 turn))
    (bounds : ∀ s ∈ Icc 0 turn, 1/2 ≤ v s ∧ v s ≤ 3) :
    ∃ T ∈ Icc (1:ℝ) 16, ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ θ T = turn ∧
      MapsTo θ (Icc 0 T) (Icc 0 turn) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt θ (v (θ t)) (Icc 0 T) t := by
  let gate := fun s : ℝ => min turn (max 0 s)
  have g : ∀ s, gate s ∈ Icc 0 turn := fun s =>
    ⟨le_min turn_pos.le (le_max_left _ _),min_le_left _ _⟩
  have cmp : Continuous (fun s => v (gate s)) :=
    cont.comp_continuous (by unfold gate; fun_prop) g
  let f := fun s : ℝ => min (v (gate s)) (12-s)
  have cf : Continuous f := cmp.min (continuous_const.sub continuous_id)
  have on (s : ℝ) (hs : s ∈ Icc 0 turn) : f s = v s := by
    have e : gate s = s := by unfold gate; rw [max_eq_right hs.1,min_eq_right hs.2]
    dsimp only [f]
    rw [e,min_eq_left (by linarith only [(bounds s hs).2,hs.2,turn_high])]
  have lb (s : ℝ) (hs : s ≤ 12) : 0 ≤ f s :=
    le_min ((by norm_num : (0:ℝ) ≤ 1/2).trans (bounds _ (g s)).1) (sub_nonneg.mpr hs)
  let F : Pt → Pt := fun x i => f (x i)
  have cF : Continuous F := continuous_pi fun i => cf.comp (continuous_apply i)
  let K : Set Pt := Icc 0 (fun _ => 12)
  have init : (0:Pt) ∈ K := ⟨le_rfl,fun _ => (by norm_num : (0:ℝ) ≤ 12)⟩
  have step (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : Pt) (hx : x ∈ K) :
      x + r • F x ∈ K := by
    exact ⟨fun i => add_nonneg (hx.1 i) (mul_nonneg hr.1 (lb _ (hx.2 i))),
      fun i => add_le_of_le_sub_left ((mul_le_of_le_one_left (lb _ (hx.2 i)) hr.2).trans
        (min_le_right (v (gate (x i))) (12-x i)))⟩
  obtain ⟨y,hy,dy⟩ := Euler.exists_path cF isCompact_Icc init zero_lt_one step
  let θ := fun s => y s 0
  have zero : θ 0 = 0 := by simp [θ,hy]
  have der (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt θ (f (θ s)) (Ici 0) s :=
    hasDerivWithinAt_pi.mp (dy s hs).2 0
  have ct : ContinuousOn θ (Ici 0) := fun s hs => (der s hs).continuousWithinAt
  have mono : MonotoneOn θ (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun s => f (θ s)) (convex_Ici 0) ct
      (fun s hs => (der s (interior_subset hs)).mono interior_subset)
      (fun s hs => lb _ ((dy s (interior_subset hs)).1.2 0))
  have before {s : ℝ} (hs : 0 ≤ s) (lo : θ s ≤ turn) :
      MapsTo θ (Icc 0 s) (Icc 0 turn) := by
    intro u hu
    exact ⟨(dy u hu.1).1.1 0,(mono hu.1 hs hu.2).trans lo⟩
  have prog {s : ℝ} (hs : 0 ≤ s) (lo : θ s ≤ turn) :
      θ 0 + 1/2*s ≤ θ s ∧ θ s ≤ θ 0 + 3*s :=
    growth hs (fun t ht => der t ht.1) (fun t ht => by
      rw [on _ (before hs lo ht)]
      exact bounds _ (before hs lo ht))
  have reach : turn ≤ θ 16 := by
    by_contra! e
    linarith only [zero,e,(prog (by norm_num) e.le).1,turn_high]
  obtain ⟨T,ht,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 16)
    (ct.mono Icc_subset_Ici_self) (show turn ∈ Icc (θ 0) (θ 16) from ⟨by rw [zero]; exact turn_pos.le,reach⟩)
  have start : 1 ≤ T := by linarith only [eq,zero,turn_low,(prog ht.1 eq.le).2]
  refine ⟨T,⟨start,ht.2⟩,θ,zero,eq,before ht.1 eq.le,?_⟩
  intro t h
  rw [← on (θ t) (before ht.1 eq.le h)]
  exact (der t h.1).mono Icc_subset_Ici_self

end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
noncomputable section


theorem flow_exact (N c : ℝ) (x y : Pt) (i : Fin 4) :
    flow N (x + c • y) i = flow N x i + c*jac x y i + c^2*quad y i := by
  fin_cases i <;> simp [flow,jac,quad,kon] <;> ring

namespace Frame
variable {a : Frame} {N : ℝ}

def baseline (a : Frame) (u : Pt) : Pt :=
  ![a.r*a.w,-a.γ*u 1,-a.γ*a.μ*u 2,-a.γ*a.ν*u 3]
def gain (a : Frame) : Pt := ![a.r,a.δ,a.γ,a.γ]

theorem jac_bend (a : Frame) (t : ℝ) (u : Pt) (i : Fin 4) :
    jac (a.P t) (a.bend t u) i =
      u 1 * jac (a.P t) (a.V t) i +
      u 2 * a.σ * jac (a.P t) a.S i + u 3 * a.σ * jac (a.P t) a.W i := by
  fin_cases i <;> simp [jac,bend,kon] <;> ring

namespace Valid
variable (h : a.Valid N)
include h

theorem renorm (t : ℝ) (u : Pt) (i : Fin 4) :
    a.γ * a.rem N t u i = a.r0 N t i + a.δ*u 1*a.r1 t i +
       a.γ*u 2*a.r2 t i + a.γ*u 3*a.r3 t i + a.δ^2*quad (a.bend t u) i := by
  simp only [rem,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have sp := h.σpos.ne'
  have gp := h.γpos.ne'
  rw [mul_add,mul_add,← mul_assoc,mul_inv_cancel₀ gp,one_mul]
  unfold γ δ
  field_simp
  ring

omit h in
theorem matrix_expansion (a : Frame) (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) (x : Pt) (i : Fin 4) :
    a.mat t u x i = (a.D t i + a.δ*u 1*a.E t i)*(x 0/a.r) +
      a.V t i*x 1 + a.S i*x 2 + a.W i*x 3 := by
  rw [mat_eval,clip_eq ((coord_le _ 1).trans hu)]
  simp [blend,core]
  ring

theorem recon (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) :
    flow N (a.chart t u) =
      a.mat t u (a.baseline u + a.γ • h.corr t u) := by
  rw [map_add,map_smul,h.corr_eq]
  funext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.renorm,matrix_expansion a t hu,
    chart,flow_exact,jac_bend]
  simp [baseline,mul_div_cancel_left₀ _ h.rpos.ne',r0,r1,r2,r3,γ]
  ring

theorem physical_law (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) (i : Fin 4) (hi : i ≠ 0) :
    h.speed t u * h.system.law t u i =
      a.loss i * (a.weight i * h.corr t u i - u i) := by
  change h.speed t u * (a.loss i / a.w * (h.error t u i - u i)) = _
  rw [mul_left_comm,mul_sub,h.error_eq t u i hi,h.speed_eq t hu]
  have w := h.ωpos.ne'
  field_simp
  ring

def velocity (h : a.Valid N) (t : ℝ) (u : Pt) : Pt :=
  ![a.r * h.speed t u, a.δ * (h.speed t u * h.system.law t u 1),
    a.γ * (h.speed t u * h.system.law t u 2),a.γ * (h.speed t u * h.system.law t u 3)]

theorem velocity_eq (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) :
    h.velocity t u = a.baseline u + a.γ • h.corr t u := by
  have r := h.rpos.ne'
  have m : a.μ ≠ 0 := (zero_lt_one.trans_le h.mp).ne'
  have n : a.ν ≠ 0 := (zero_lt_one.trans_le h.np).ne'
  funext i
  fin_cases i <;> simp [velocity,baseline,h.physical_law t hu,loss,weight]
  · rw [h.speed_eq t hu,adjust]
    field_simp
  · unfold γ; ring
  · field_simp; ring
  · field_simp; ring

theorem identity (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) :
    flow N (a.chart t u) = a.mat t u (h.velocity t u) := by
  rw [h.velocity_eq t hu]
  exact h.recon t hu

theorem transverse (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) :
    0 < h.inv t u (flow N (a.chart t u)) 0 := by
  rw [h.identity t hu,h.undo]
  exact mul_pos h.rpos (h.speed_p _ _)
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
noncomputable section

namespace Frame
variable {a : Frame} {N : ℝ}

def along (a : Frame) (t : ℝ) (u v : Pt) : Pt := fun i =>
   a.D t i + a.δ * (v 1*a.V t i + u 1*a.E t i + v 2*(a.σ * a.S i) + v 3*(a.σ * a.W i))

namespace Valid
variable (h : a.Valid N)
include h

theorem chart_deriv {x : ℝ → Pt} (tr : h.system.Track x) {t : ℝ} (ht : t ∈ Icc 0 turn) :
    HasDerivWithinAt (fun s => a.chart s (x s))
      (a.along t (x t) (h.system.law t (x t))) (Icc 0 turn) t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have du := hasDerivWithinAt_pi.mp ((tr.diff t ht).mono (show Icc 0 turn ⊆ Ici 0 from Icc_subset_Ici_self))
  have dp := (hasDerivAt_pi.mp (h.pD t) i).hasDerivWithinAt (s:=Icc 0 turn)
  have dv := (hasDerivAt_pi.mp (h.vE t) i).hasDerivWithinAt (s:=Icc 0 turn)
  exact dp.fun_add (((((du 1).fun_mul dv).fun_add ((du 2).mul_const (a.σ*a.S i))).fun_add
    ((du 3).mul_const (a.σ*a.W i))).const_mul a.δ)

theorem speed_along (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) :
    h.speed t u • a.along t u (h.system.law t u) = flow N (a.chart t u) := by
  rw [h.identity t hu]
  funext i
  rw [Pi.smul_apply,smul_eq_mul,matrix_expansion a t hu]
  simp [along,velocity,γ,mul_div_cancel_left₀ _ h.rpos.ne']
  ring

theorem leg {u : Pt} (hu : u ∈ face) :
    ∃ T ∈ Icc (1:ℝ) 16, ∃ y : ℝ → Pt, y 0 = a.chart 0 u ∧
      y T = a.chart 0 (h.system.ret u) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (flow N (y t)) (Icc 0 T) t := by
  let x := h.system.path u
  have tr : h.system.Track x := h.system.path_ok hu
  let v := fun s => h.speed s (x s)
  have cpair : ContinuousOn (fun s => (s,x s)) (Icc 0 turn) := continuousOn_id.prodMk tr.cont
  have c : ContinuousOn v (Icc 0 turn) := by
    have tmp := h.speed_cont.comp_continuousOn cpair
    exact tmp
  have bd (s : ℝ) (hs : s ∈ Icc 0 turn) : 1/2 ≤ v s ∧ v s ≤ 3 :=
    ⟨h.speed_lo _ _, h.speed_hi _ (tr.ok s hs).2⟩
  obtain ⟨T,ht,θ,z,e,maps,dθ⟩ := clock c bd
  refine ⟨T,ht,fun t => a.chart (θ t) (x (θ t)),?_,?_,?_⟩
  · dsimp only [x]
    rw [z,h.system.path_start hu]
  · have p : a.P turn = a.P 0 := by simpa [turn] using h.pT 0
    have q : a.V turn = a.V 0 := by simpa [turn] using h.vT 0
    dsimp only
    rw [e,chart,bend,p,q]
    rfl
  · intro t hT
    have k := (h.chart_deriv tr (maps hT)).scomp t (dθ t hT) maps
    exact k.congr_deriv (h.speed_along _ (tr.ok _ (maps hT)).2)

theorem physical_leg {b : ℝ} (bp : 0 < b) (en : N = nw b) {u : Pt} (hu : u ∈ face) :
    ∃ T ∈ Icc (1:ℝ) 16, ∃ y : ℝ → Pt, y 0 = a.chart 0 u ∧
      y T = a.chart 0 (h.system.ret u) ∧ Walk b y T := by
  obtain ⟨T,ht,y,z,f,d⟩ := h.leg hu
  rw [en,flow_eq bp] at d
  exact ⟨T,ht,y,z,f,d⟩

theorem nonzero (t : ℝ) {u : Pt} (hu : ‖u‖ ≤ 1) : flow N (a.chart t u) ≠ 0 := by
  intro e
  have f := h.transverse t hu
  have z : h.inv t u 0 = 0 := by simpa only [map_zero] using h.undo t u 0
  rw [e,z] at f
  exact (lt_irrefl (0:ℝ)) f

theorem periodic {b : ℝ} (bp : 0 < b) (en : N = nw b) {u : Pt} (hu : u ∈ face)
    (fix : h.system.ret u = u) :
    ∃ T ∈ Icc (1:ℝ) 16, ∃ g, orbit b g ∧ g 0 = a.chart 0 u ∧
       Function.Periodic g T ∧ rhs b (g 0) ≠ 0 := by
  obtain ⟨T,ht,y,z,f,d⟩ := h.physical_leg bp en hu
  have tp := zero_lt_one.trans_le ht.1
  obtain ⟨g,dg,start,per⟩ := d.repeat_loop tp (by rw [f,fix,z])
  refine ⟨T,ht,g,dg,start.trans z,per,?_⟩
  have e := h.nonzero 0 hu.2
  rw [en,flow_eq bp] at e
  rwa [start,z]
end Valid
end Frame
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Frame.Valid
variable {a : Frame} {N b T : ℝ} {p : Pt} {g x : ℝ → Pt}
variable (h : a.Valid N)
include h

def liftL (h : a.Valid N) (p : Pt) : Pt →ₗ[ℝ] Pt where
  toFun := h.inv 0 p
  map_add' x y := by apply h.mat_inj 0 p; rw [map_add,h.solve,h.solve,h.solve]
  map_smul' c x := by
    apply h.mat_inj 0 p
    simp only [RingHom.id_apply,map_smul,h.solve]

def liftC (h : a.Valid N) (p : Pt) : Pt →L[ℝ] Pt :=
  (h.liftL p).mkContinuous 35 (fun x => by
    change ‖h.inv 0 p x‖ ≤ _
    have e := h.mat_bound 0 p (h.inv 0 p x)
    rwa [h.solve] at e)

def mark (h : a.Valid N) (p x : Pt) := - h.liftC p (x - a.P 0) 0
def read (h : a.Valid N) (p x : Pt) : Pt := fun i =>
  h.liftC p (x - a.P 0) i / a.gain i

theorem mark_cont (p : Pt) : Continuous (h.mark p) := by
  unfold mark
  fun_prop

theorem read_cont (p : Pt) : Continuous (h.read p) := by
  unfold read
  fun_prop

theorem gain_pos (i : Fin 4) : 0 < a.gain i := by
  fin_cases i
  · exact h.rpos
  · exact h.δpos
  · exact h.γpos
  · exact h.γpos

theorem lift_eq (p u : Pt) (hu : u 0 = 0) :
    h.liftC p (a.chart 0 u - a.P 0) = (fun i => a.gain i * u i) := by
  change h.inv 0 p _ = _
  apply h.mat_inj 0 p
  rw [h.solve]
  funext i
  simp [mat_eval,blend,core,gain,hu,chart,bend,γ]
  ring

theorem marked (hp : p ∈ face) : h.mark p (a.chart 0 p) = 0 := by
  simp [mark,h.lift_eq p p hp.1,hp.1]

theorem read_start (hp : p ∈ face) : h.read p (a.chart 0 p) = p := by
  funext i
  rw [read,h.lift_eq p p hp.1,mul_div_cancel_left₀ _ (h.gain_pos i).ne']

theorem read_hit {z : Pt} (hz : h.mark p z = 0) :
    h.read p z 0 = 0 ∧ a.chart 0 (h.read p z) = z := by
  have e : h.liftC p (z - a.P 0) 0 = 0 := neg_eq_zero.mp hz
  have m : h.read p z 0 = 0 := by rw [read,e,zero_div]
  refine ⟨m,?_⟩
  suffices a.chart 0 (h.read p z) - a.P 0 = z - a.P 0 from sub_left_injective this
  apply (show Function.Injective (h.liftC p) from fun x y he => by
    change h.inv 0 p x = h.inv 0 p y at he
    simpa only [h.solve] using congrArg (a.mat 0 p) he)
  rw [h.lift_eq p _ m]
  funext i
  exact mul_div_cancel₀ _ (h.gain_pos i).ne'

theorem capture (bp : 0 < b) (en : N = nw b) (hp : p ∈ face) (ins : ‖p‖ ≤ 1/4)
    (dg : orbit b g) (ht : 0 < T) (hit : g T = a.chart 0 p)
    {r ε : ℝ} (pr : 0 < r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Ahead b x → dist (x 0) (g 0) < δ →
       ∃ v : ℝ, 0 < v ∧ (∀ t ∈ Icc 0 v, dist (x t) (g t) < ε) ∧
         ∃ q ∈ face, dist q p < r ∧ x v = a.chart 0 q := by
  obtain ⟨R,hr,near⟩ := Metric.continuousAt_iff.mp
    ((h.read_cont p).continuousAt (x:=a.chart 0 p)) (min r (1/2)) (lt_min pr (by norm_num))
  have sectional (z : Pt) (hz : dist z (a.chart 0 p) < R) (e : h.mark p z = 0) :
      ∃ q ∈ face, dist q p < r ∧ z = a.chart 0 q := by
    have m := near hz
    rw [h.read_start hp,lt_min_iff] at m
    obtain ⟨z0,zz⟩ := h.read_hit e
    rw [dist_eq_norm] at m
    exact ⟨_,⟨z0,by linarith only [m.2,ins,norm_le_norm_sub_add (h.read p z) p]⟩,
      by rw [dist_eq_norm]; exact m.1,zz.symm⟩
  obtain ⟨ρ,hρ,close⟩ := Metric.continuousAt_iff.mp (dg T).continuousAt _ (half_pos hr)
  have st : h.mark p (g T) = 0 := by rw [hit,h.marked hp]
  have der : HasDerivAt (fun t => h.mark p (g t)) (-(h.liftC p (rhs b (g T)) 0)) T :=
    (hasDerivAt_pi.mp ((h.liftC p).hasFDerivAt.comp_hasDerivAt T
      ((dg T).sub_const (a.P 0))) 0).neg
  have dn : -(h.liftC p (rhs b (g T)) 0) < 0 := by
    rw [neg_lt_zero,hit,← flow_eq bp,← en]
    exact h.transverse 0 hp.2
  obtain ⟨l,u,pl,lt,tu,ll,uu,sl,su⟩ := strict_crossing ht hρ st der dn
  have left : ∀ᶠ z in 𝓝 (g l), 0 < h.mark p z :=
    (h.mark_cont p).continuousAt.eventually (lt_mem_nhds sl)
  have right : ∀ᶠ z in 𝓝 (g u), h.mark p z < 0 :=
    (h.mark_cont p).continuousAt.eventually (gt_mem_nhds su)
  obtain ⟨L,hL,left'⟩ := Metric.eventually_nhds_iff.mp left
  obtain ⟨D,hD,right'⟩ := Metric.eventually_nhds_iff.mp right
  let B := min (min L D) (min ε (R/2))
  have bn : 0 < B := lt_min (lt_min hL hD) (lt_min he (half_pos hr))
  obtain ⟨δ,pδ,track⟩ := (dg.ahead.walk u).shadow bn
  refine ⟨δ,pδ,?_⟩
  intro x a near
  have run := track x (a.walk u) near
  have pu' := pl.trans (lt.trans tu)
  have sl' := left' ((run l ⟨pl.le,(lt.trans tu).le⟩).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  have su' := right' ((run u ⟨pu'.le,le_rfl⟩).trans_le
    ((min_le_left _ _).trans (min_le_right _ _)))
  have ce : ContinuousOn (fun s => h.mark p (x s)) (Icc l u) :=
    (h.mark_cont p).comp_continuousOn ((a.walk u).cont.mono (Icc_subset_Icc_left pl.le))
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' (lt.trans tu).le ce
    (show (0:ℝ) ∈ Icc _ _ from ⟨su'.le,sl'.le⟩)
  have pv := pl.trans_le hv.1
  refine ⟨v,pv,fun t ht' => (run t ⟨ht'.1,ht'.2.trans hv.2⟩).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)),sectional _ ?_ ev⟩
  have ctr := close (x:=v) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1,hv.2])
  rw [hit] at ctr
  have half : dist (x v) (g v) < R/2 :=
    (run v ⟨pv.le,hv.2⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact (dist_triangle _ (g v) _).trans_lt (by linarith only [half,ctr])
end Frame.Valid
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Frame.Valid
variable {a : Frame} {N b T : ℝ} {p : Pt} {g x : ℝ → Pt}
variable (h : a.Valid N)
include h

theorem chart_zero : Continuous (a.chart 0) :=
  h.chart_cont.comp (continuous_const.prodMk continuous_id)

theorem local_track (bp : 0 < b) (en : N = nw b) (hp : p ∈ face)
    (fix : h.system.ret p = p) (ins : ‖p‖ ≤ 1/4) (dg : orbit b g)
    (ht : 0 < T) (hit : g T = g 0) (start : g 0 = a.chart 0 p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Ahead b x → dist (x 0) (g 0) < δ →
       (∀ t : ℝ, 0 ≤ t → ∃ s : ℝ, dist (x t) (g s) < ε) ∧ g 0 ∈ omega4 x := by
  obtain ⟨ρ,pr,track⟩ := (dg.ahead.walk 16).shadow he
  obtain ⟨r,rp,close⟩ := Metric.continuousAt_iff.mp
    (h.chart_zero.continuousAt (x:=p)) ρ pr
  obtain ⟨δ,pδ,enter⟩ := h.capture bp en hp ins dg ht (hit.trans start) rp he
  refine ⟨δ,pδ,?_⟩
  intro x dx hx
  obtain ⟨v,pv,first,q,hq,near,arr⟩ := enter x dx hx
  let Q := fun n : ℕ => h.system.ret^[n] q
  have sm (n : ℕ) : dist (Q n) p < r := by
    induction n with
    | zero => exact near
    | succ n ih =>
      have e := h.system.weak (h.system.iterate_mem hq n) hp
      rw [fix] at e
      unfold Q
      rw [Function.iterate_succ_apply']
      exact e.trans_lt ih
  have reaches (n : ℕ) : ∃ t : ℝ, (n:ℝ) ≤ t ∧ x t = a.chart 0 (Q n) ∧
      ∀ s ∈ Icc 0 t, ∃ w : ℝ, dist (x s) (g w) < ε := by
    induction n with
    | zero => exact ⟨v,by simpa using pv.le,arr,fun s hs => ⟨s,first s hs⟩⟩
    | succ n ih =>
      obtain ⟨t,nt,eq,prev⟩ := ih
      have pt := (Nat.cast_nonneg (α:=ℝ) n).trans nt
      obtain ⟨L,hl,y,y0,yL,dy⟩ := h.physical_leg bp en (h.system.iterate_mem hq n)
      have same := ((dx.shift pt).walk L).unique dy (by simpa [Q] using eq.trans y0.symm)
      have run := track _ ((dx.shift pt).walk 16) (by simpa only [add_zero,eq,start] using close (sm n))
      refine ⟨t+L,by push_cast; linarith only [nt,hl.1],?_,?_⟩
      · unfold Q
        rw [Function.iterate_succ_apply']
        exact (same (right_mem_Icc.mpr (zero_le_one.trans hl.1))).trans yL
      · intro s hs
        rcases le_total s t with le|ge
        · exact prev s ⟨hs.1,le⟩
        · refine ⟨s-t,?_⟩
          simpa only [add_sub_cancel] using run (s-t)
            ⟨sub_nonneg.mpr ge,by linarith only [hs.2,hl.2]⟩
  constructor
  · intro s ps
    obtain ⟨n,hn⟩ := exists_nat_gt s
    obtain ⟨t,nt,_,tr⟩ := reaches n
    exact tr s ⟨ps,hn.le.trans nt⟩
  · apply mapClusterPt_iff_frequently.mpr
    intro U hU
    rw [start] at hU
    have tend : Tendsto (fun n => a.chart 0 (Q n)) atTop (𝓝 (a.chart 0 p)) :=
      (h.chart_zero.tendsto p).comp (h.system.iterates hq hp fix)
    apply frequently_atTop.mpr
    intro s
    obtain ⟨m,hm⟩ := exists_nat_gt s
    obtain ⟨n,eq,mn⟩ := ((tend.eventually hU).and (eventually_ge_atTop m)).exists
    obtain ⟨t,nt,e,_⟩ := reaches n
    exact ⟨t,hm.le.trans ((Nat.cast_le.mpr mn).trans nt),by rwa [e]⟩

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem original_track (bp : 0 < b) (bu : b < 1) (en : N = nw b) (hp : p ∈ face)
    (fix : h.system.ret p = p) (ins : ‖p‖ ≤ 1/4) (dg : orbit b g)
    (ht : 0 < T) (per : Function.Periodic g T) (start : g 0 = a.chart 0 p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, IsSolution N x → dist (x 0) (restore (g 0)) < δ →
       (∀ t : ℝ, 0 ≤ t → ∃ s ∈ Icc 0 T, dist (x t) (restore (g s)) < ε) ∧
       restore (g 0) ∈ omega4 x := by
  obtain ⟨r,rp,tr⟩ := h.local_track bp en hp fix ins dg ht
    (by simpa using per 0) start he
  obtain ⟨δ,pδ,near⟩ := Metric.continuousAt_iff.mp
    (encode_cont.continuousAt (x:=restore (g 0))) r rp
  refine ⟨δ,pδ,?_⟩
  intro x dx hx
  have d := encode_forward bp bu (x:=x) (by rwa [← en])
  have cl := near hx
  rw [encode_restore] at cl
  obtain ⟨all,anc⟩ := tr _ d cl
  constructor
  · intro t pt
    obtain ⟨s,hs⟩ := all t pt
    obtain ⟨v,hv,eq⟩ := (show g s ∈ g '' Icc 0 T by
      rw [← period_image ht per]; exact ⟨s,rfl⟩)
    refine ⟨v,hv,?_⟩
    rw [eq]
    simpa only [restore_encode] using (restore_dist _ _).trans_lt hs
  · apply mapClusterPt_iff_frequently.mpr
    intro U hU
    have c : Continuous restore := by unfold restore; fun_prop
    have freq := mapClusterPt_iff_frequently.mp anc _ (c.continuousAt.preimage_mem_nhds hU)
    exact freq.mono (fun t hmem => by
      change restore (encode (x t)) ∈ U at hmem
      rwa [restore_encode] at hmem)
end Frame.Valid
end
end AGlob.Entry.Rotor

namespace AGlob.Entry.Rotor
open Filter Set Topology Bio.oncolytic_virotherapy_abernathy_conjecture
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

/-- A positive nonconstant periodic solution, stable at the chosen phase,
    and an open neighborhood of the entire orbit in its basin. -/
def LocalCycle (N : ℝ) : Prop :=
  ∃ T ∈ Icc (1:ℝ) 16, ∃ f : ℝ → State, PeriodicData N T f ∧
    (∀ t, InPosOrthant (f t)) ∧
    (∀ t, HasDerivAt f (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (f t)) t) ∧
    StableAt N f T ∧ ∃ U : Set State, IsOpen U ∧ Set.range f ⊆ U ∧
      ∀ x, IsSolution N x → x 0 ∈ U → Approaches x f T

theorem whole_basin {b T : ℝ} {g : ℝ → Pt} (bp : 0 < b) (bu : b < 1)
    (dg : orbit b g) (ht : 0 < T) (per : Function.Periodic g T)
    {r : ℝ} (rp : 0 < r)
    (near : ∀ x, IsSolution (nw b) x → dist (x 0) (restore (g 0)) < r →
      Approaches x (fun t => restore (g t)) T) :
    ∃ U : Set State, IsOpen U ∧ Set.range (fun t => restore (g t)) ⊆ U ∧
      ∀ x, IsSolution (nw b) x → x 0 ∈ U → Approaches x (fun t => restore (g t)) T := by
  let B := {z : State | ∀ x, IsSolution (nw b) x → x 0 = z → Approaches x (fun t => restore (g t)) T}
  refine ⟨interior B,isOpen_interior,?_,fun x dx hx => interior_subset hx x dx rfl⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨s,hs,e⟩ := (show g v ∈ g '' Icc 0 T by
    rw [← period_image ht per]; exact ⟨v,rfl⟩)
  let L := T + T - s
  have lp : 0 < L := by unfold L; linarith only [ht,hs.2]
  have cyc : g (s+L) = g 0 := by
    rw [show s+L = 0+T+T by unfold L; ring,per,per]
  obtain ⟨ρ,pr,track⟩ := ((dg.ahead.shift hs.1).walk L).shadow rp
  apply mem_interior_iff_mem_nhds.mpr
  have mem : encode ⁻¹' Metric.ball (g s) ρ ∈ 𝓝 (restore (g v)) :=
    encode_cont.continuousAt.preimage_mem_nhds (by rw [encode_restore,e]; exact Metric.ball_mem_nhds _ pr)
  apply mem_of_superset mem
  intro z hz x dx eq
  have cl : dist (encode (x 0)) (g s) < ρ := by rw [eq]; exact hz
  have w := track _ ((encode_forward bp bu dx).walk L)
    (by simpa only [add_zero] using cl) L (right_mem_Icc.mpr lp.le)
  rw [cyc] at w
  have arr := near _ (positive_shift dx lp) (by
    simpa only [add_zero,restore_encode] using (restore_dist _ _).trans_lt w)
  intro ε hp
  obtain ⟨A,hA⟩ := eventually_atTop.1 (arr ε hp)
  filter_upwards [eventually_ge_atTop (L+A)] with t h
  simpa only [add_sub_cancel] using hA (t-L) (by linarith)

theorem Frame.Valid.local_cycle {a : Frame} {N : ℝ} (h : a.Valid N)
    (hn : 0 < N) (hi : N < δ_V) : LocalCycle N := by
  obtain ⟨b,bp,bu,rfl⟩ := nw_cover hn hi
  obtain ⟨p,hp,ins,fix,_⟩ := h.system.fixed
  obtain ⟨T,ht,g,dg,z,per,nz⟩ := h.periodic bp rfl hp fix
  have tp := zero_lt_one.trans_le ht.1
  have pos := dg.positive_periodic bp bu (fun i => by rw [z]; exact h.pos_chart 0 hp.2 i) tp per
  let f := fun t => restore (g t)
  have fpos (t : ℝ) : InPosOrthant (f t) := fun i => mul_pos (factor_pos i) (pos t i)
  have df := restore_orbit bp bu dg
  have sol : IsSolution (nw b) f :=
    ⟨fun t _ i => (fpos t i).le,fun t _ => (df t).hasDerivWithinAt⟩
  have varies : ∃ t, f t ≠ f 0 := by
    by_contra! constant
    have e : g = fun _ => g 0 := by
      funext t
      simpa only [f,encode_restore] using congrArg encode (constant t)
    have d := dg 0
    rw [e] at d
    exact nz (d.unique (hasDerivAt_const _ _))
  have stable : StableAt (nw b) f T := by
    intro ε hp'
    obtain ⟨δ,pδ,w⟩ := h.original_track bp bu rfl hp fix ins dg tp per z hp'
    exact ⟨δ,pδ,fun x dx hx => (w x dx hx).1⟩
  obtain ⟨r,rp,w⟩ := h.original_track bp bu rfl hp fix ins dg tp per z zero_lt_one
  refine ⟨T,ht,f,⟨sol,fpos 0 0,tp,fun t => congrArg restore (per t),varies⟩,fpos,df,stable,?_⟩
  exact whole_basin bp bu dg tp per rp (fun x dx hx => attraction_of_anchor dx stable (w x dx hx).2)

/-- An explicit instance of the local cycle variant of part (b).
    The threshold inequalities and every hypothesis of the rotating frame
    certificate are discharged in Lean. -/
theorem certified_cycle :
    ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧ 0 < (0.000819194611143281390411:ℝ) ∧
      0.000819194611143281390411 < N₀ ∧ LocalCycle 0.000819194611143281390411 := by
  obtain ⟨N₀,H,lo,_⟩ := cutoff
  have pos : 0 < target := by norm_num [target]
  exact ⟨N₀,H,pos,lo,Seed.model_valid.local_cycle pos (lo.trans H.2.1)⟩

end
end AGlob.Entry.Rotor

#print axioms AGlob.Entry.Rotor.Seed.model_valid
#print axioms AGlob.Entry.Rotor.Damping.Track.contraction
#print axioms AGlob.Entry.Rotor.Frame.Valid.physical_leg
#print axioms AGlob.Entry.Rotor.certified_cycle

namespace AGlob.Entry.Rotor.Family
set_option autoImplicit false
set_option maxHeartbeats 1000000
abbrev Poly := List Harm
def fast (p q : Harm) : Harm :=
  if p.den = q.den then ⟨plus p.a q.a,plus p.b q.b,p.den,p.hp⟩ else p+q
theorem fast_ev (p q : Harm) (t : ℝ) : (fast p q).ev t = p.ev t + q.ev t := by
  unfold fast
  split
  next h => simp only [Harm.ev,val_plus,h]; ring
  next => exact Harm.ev_add _ _ _
def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => fast a b :: add p q
def mul (q : Poly) : Poly → Poly
  | [] => []
  | a::p => add (q.map (a * ·)) (Harm.lit 0 1 :: mul q p)
noncomputable def ev (s t : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => a.ev t + s*ev s t p
variable (s t : ℝ) (p q : Poly)
@[simp] theorem eadd : ev s t (add p q) = ev s t p + ev s t q := by
  induction p generalizing q with
  | nil => simp [ev,add]
  | cons a p ih => cases q <;> simp [ev,add,fast_ev,ih] <;> ring
@[simp] theorem esc (a : Harm) : ev s t (p.map (a * ·)) = a.ev t * ev s t p := by
  induction p <;> simp [ev, *] <;> ring
@[simp] theorem emul : ev s t (mul q p) = ev s t p * ev s t q := by
  induction p <;> simp [mul,ev, *] <;> ring
def sub (p q : Poly) := add p (q.map Neg.neg)
@[simp] theorem esub : ev s t (sub p q) = ev s t p - ev s t q := by
  have e : ev s t (q.map Neg.neg) = - ev s t q := by
    induction q <;> simp [ev, *] <;> ring
  rw [sub,eadd,e,sub_eq_add_neg]
def dot (p : Poly) := p.map Harm.dot
theorem diff : HasDerivAt (fun u => ev s u p) (ev s t (dot p)) t := by
  induction p with
  | nil => simp [ev,dot,hasDerivAt_const]
  | cons a p ih =>
    simp only [ev,dot,List.map_cons]
    exact (a.diff t).fun_add (ih.const_mul s)
theorem cont : Continuous (fun u => ev s u p) :=
  continuous_iff_continuousAt.mpr fun u => (diff s u p).continuousAt
theorem per : Function.Periodic (fun u => ev s u p) (2*Real.pi) := by
  intro u
  induction p with
  | nil => rfl
  | cons a p ih => simp only [ev,a.per u,ih]
def test (p : Poly) (n d : ℕ) := p.all fun a => a.small n d
theorem sound {n d : ℕ} (hs : |s| ≤ 1) (hd : 0 < d) (ok : test p n d) :
    |ev s t p| ≤ (p.length:ℝ)*((n:ℝ)/d) := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [test,List.all_cons,Bool.and_eq_true] at ok
    rw [ev,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply ((abs_add_le _ _).trans (add_le_add (Harm.sound _ ok.1 hd t) (mag hs (ih ok.2)))).trans
    linarith
theorem certify {n d l : ℕ} (hs : |s| ≤ 1) (hd : 0 < d) (ok : test p n d)
    (len : p.length ≤ l) : |ev s t p| ≤ (l:ℝ)*((n:ℝ)/d) :=
  (sound s t p hs hd ok).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by positivity))
end AGlob.Entry.Rotor.Family


namespace AGlob.Entry.Rotor.Family.Big
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

abbrev PV := Fin 4 → Poly

def P : PV := ![[⟨[265431625763832529950526199661755413641337292030954149763513738360994094650093591924155233707317],[],Seed.den,Seed.denP⟩, ⟨[0, -191118240772947928416648992170404582665789358706094877769117727678011587345056647286817491],[-851812536697915311131325313112163250843295530434804768445236963832550232082062056126345357],Seed.den,Seed.denP⟩, ⟨[1098059118260423813126628578575372552368157119540408492779682457615371790252614866406, 0, -1883876564470167098393491054901075096867221143039507365971564356626237828477644292730],[0, -425086487099057046436270253490227640330583469769296866952660771345863474129699760778],Seed.den,Seed.denP⟩, ⟨[0, 2655830425491601175437883197432124970965925150715198184278678004855541597593134, 0, -3896317684372185539963236060720957686212501302507215350701900303236338867595198],[-4181350417523282260439364027998357856976269935199338595246821747435923141120964, 0, 2723823632127684593021685330875919762846348068230774200534436374545122466395385],Seed.den,Seed.denP⟩, ⟨[8017972607189859134833655252011125496099926791889758853466013984949944264, 0, -11536586585340106819251779752014397658353821725075350366734349687451616732, 0, -2327072884928607936724354627022783193369208183772905961646985792614165775],[0, -12317560259214424724431659532737134711248930159069685027984382419847294068, 0, 12516930066104420483051763383584731525200028738545019586497099250317660299],Seed.den,Seed.denP⟩, ⟨[0, 46678852868127177366696838915374218160604844315811752672775054241808, 0, -79112191338485917552952447912792245698006858831444980493857252743079, 0, 19174754599359000821499525309723883315647333931409106947257098777879],[-42195645480575521332621785652454087162229568078173007069709437362676, 0, 772497358168322237289971664091198827770012026600290879461645228824, 0, 29278894484287507297473859189823624952399536019355750031800953214071],Seed.den,Seed.denP⟩, ⟨[92364317792615703722706556494885936244147896041005441808527502, 0, -27607439194397515447232358854788982198900291600531394518611443, 0, -227854173336311818924428166917800479672558974946155343909320216, 0, 94357745227315049953403155106072784576000436055930593839572735],[0, -182576606359327048338787734207237552441074400887637391025084880, 0, 183561541826007740998024045441145790478513349407323102173529582, 0, 22745800193939642153173875502246883364132609966913021086997832],Seed.den,Seed.denP⟩, ⟨[0, 685569753215065563484469117469285077462008746318695432956, 0, -980521381595797291834323331198807356160287578872005751506, 0, -121197131553221777956068440677249554918384895192127755263, 0, 235675266011285823188958208772879577565710567476760764054],[-553447551259419816101668430015796604271444448437975381571, 0, -346916846997699996299825197040261071051417422959023013149, 0, 900523963469347215086289005649028741464834844046766648634, 0, -132070123869566955028639320287563479352382748959284784546],Seed.den,Seed.denP⟩, ⟨[1301013864628375243486230709623304106556546452869249, 0, 749742653339785823570713757251693125768691741965259, 0, -5187252606885763640514966587213272728433255313786344, 0, 1966125084456406322413836008679040943109381351521869, 0, 235568870964499787718735808036573573275581341069759],[0, -2674564790982584843311704507504286983166286700098762, 0, 1734629787172226208844092983101224229883420377805036, 0, 2195983919351370490767347199367882124028656171935209, 0, -715309933290487817167908438088065672359104899321104],Seed.den,Seed.denP⟩, ⟨[0, 10259104795470403244360605050607413316548253690, 0, -10321308586283124082800648928693030126053792904, 0, -12174477515389420901297150514274002780921607935, 0, 10309686592329458070928382098244390607441246399, 0, -855397813394311165579732082711760119453366672],[-8310258612465122856992716092932407986674603780, 0, -8631183704614116583988557661956599766434095354, 0, 16497333174142204484602661579775352217009616685, 0, 566103708333479556386297825588251143668268817, 0, -1918279529684197887318879255891186848619236866],Seed.den,Seed.denP⟩, ⟨[20536302291245777598485969804260048420718, 0, 22229980901165907398084239866611258214904, 0, -89174614660298321298450852457624741887008, 0, 10778980103776505710950611340663152058166, 0, 27109069476261557251415511749168320526067, 0, -5355004436136728695728539997032817736462],[0, -40845920385762839477972601617250376650698, 0, 8772899387661559511920618930906942033891, 0, 65170798294518684046714157496674435132486, 0, -20185347957295344995864438573617789972924, 0, -2373296590123403321045692553917427201425],Seed.den,Seed.denP⟩, ⟨[0, 160087931133214738209170515161100202, 0, -92659897748066225380318519773117894, 0, -336348887147736697757447438174936875, 0, 216634409912023965224720073990307636, 0, 21469230166432980257466829587236351, 0, -15529430656903506822576156460303783],[-135401103499121643748838857171761339, 0, -170846014459470316611089148904375468, 0, 251430098309258119766137093317091129, 0, 120122295233720414922611731404300431, 0, -98868121099916706066541333468733634, 0, 5046234396919944435308566002261504],Seed.den,Seed.denP⟩, ⟨[347759490762256782615663830386, 0, 463620127393023236168751043348, 0, -1386428936739906949577976074527, 0, -413934684043529363475621133450, 0, 956999137357014536692675033534, 0, -163879856526847790315635566077, 0, -22904839263135141080957559120],[0, -652338453344078828220211427845, 0, -123097637257472909245707495937, 0, 1405705170906816592837981134915, 0, -214779314120245838730718431873, 0, -255920530476927780993050984537, 0, 39310563366056480232661159767],Seed.den,Seed.denP⟩, ⟨[0, 2601675979907442395448452, 0, -533628948336758598278837, 0, -7095356781509972589720667, 0, 2950490433374698301670186, 0, 2179036321741445702557625, 0, -939971644866378258314319, 0, 25109027241196796221040],[-2327538332371899556318822, 0, -3186563591771319355182530, 0, 3489897562269766243143005, 0, 4183315706571528524460721, 0, -2558450566364675804843357, 0, -222163406031349680595589, 0, 124179375677406150321388],Seed.den,Seed.denP⟩, ⟨[],[],Seed.den,Seed.denP⟩], [⟨[733597564995573643779398909130764800803863083116274023754643309582971777567275723153510231078309],[],Seed.den,Seed.denP⟩, ⟨[0, 4000812838824839550443810993998898728201784624671981089628356130379210502076274804683865356],[-4212552782231200388138271942392844613509330093866167999917797990902753719594995409452783239],Seed.den,Seed.denP⟩, ⟨[-694649175356586795569737251139718179091362225021349320446610548768022276652765166182, 0, 1082190387688398014532164549578433509853524746547904828989280343120967937192931129522],[0, -28326140424102400286840658756902094508461525727748375154623613596208185858779962931690],Seed.den,Seed.denP⟩, ⟨[0, 60059123819257878084661706880363863959518569750510983514974963592204473589933485, 0, -71818936643579753644163751480800495267452413844913038857482025139092678070592948],[28521589826869964280544262069277021185145024916819295949325764726803014930267991, 0, -89867646290152394373137798285603403250759201341027769720158625179009069152874867],Seed.den,Seed.denP⟩, ⟨[-84775263781297137549100504356643913575462023462960274800460221822083249409, 0, 478299071895372451609764539236773598250169018403058092142625747988399364754, 0, -415332496006125289707046956621456716437642170605481907282123744713295684006],[0, -80939037229195935431375532041630562240302278153655606405852595279150067809, 0, -77926638049766656338366159656297492859511817392343238773705458939166270997],Seed.den,Seed.denP⟩, ⟨[0, -13180038122229663402286853620517154454402016142230586292836104441178, 0, 1161686005169718409299968023404553671739643089844769466144517210774972, 0, -1263070662051055200740675591411264995057704172066222771265352658103643],[333379899297276619662183715561124190280815314888718112852226062367601, 0, -1566922107761955534171100599412615107446130040522275975861380549907762, 0, 731537603705347883688471938090392749996890457296353140835457096515445],Seed.den,Seed.denP⟩, ⟨[-1072544001421905496455949261517753309585430846249182344786679621, 0, 5524694640105825162697147931542105791679291485627527465562735689, 0, -3237611235723993977081130495973121738143094282870549368611042785, 0, -1594479059646483687528361376473177580577465425696815318344462871],[0, 903184557271071904287670145930188757198130649494819713922270466, 0, -7078904422399154970156102776936573001576661578836614162654547410, 0, 4567123639711476028046145441054117865814611079534275132426092708],Seed.den,Seed.denP⟩, ⟨[0, -5331069497802037616720471202620737594487622667890076112100, 0, 35236925444379245826473169479958372296698310179552417311593, 0, -37265108862502063146159634777582333430222967619697770614607, 0, 5682525375057231077283974118997065139967202870200592809305],[4125833148208754894251336787336057021347688519732709925023, 0, -14768877102499165944416679320343659092493860821125487943335, 0, -9224303342918386172627763192641352676832263139263149001914, 0, 14492314230639852153265561451979250101593940270799467707713],Seed.den,Seed.denP⟩, ⟨[-14287912241585610341426652550389880053311574226217166, 0, 47962945770832985876854084544633489541557793722486309, 0, 64445831316421824566820172383844301268652992170063546, 0, -147540132043786677404831415020578697462600776449794480, 0, 43287883590889931744154386666770866590323528678876814],[0, 26510055763841875076842759990845140738871732726053976, 0, -136803222081696482401246083064988171141584967801929613, 0, 68936055051195004067284392931393361063922310280603780, 0, 22966784595030682436647694455702527618287511519239405],Seed.den,Seed.denP⟩, ⟨[0, -116714124671455665851484473625064832802554027187, 0, 592120038355362354060474786680922024830464162248, 0, -402454173817523302490407757916494714672204929925, 0, -247035374057854492340589597977946137233927740604, 0, 147964856046447612856780017372024000320218064680],[56029142445080039172061874082510629360273313284, 0, -100843030607560041921618750250701901197904664329, 0, -503003221230124822881734739903535885194281550509, 0, 516549997996158233089132560533216264371231570775, 0, -33297834231734714698262857973902451440540992398],Seed.den,Seed.denP⟩, ⟨[-205287006566314926849189280645283282683632, 0, 297172742625729339970432291716181879099304, 0, 2449703297458653560958108815198561755801011, 0, -3574600980150721481541795405937239166556376, 0, 655941196897299664215228548380233888577042, 0, 276726764938461703447125391619715908938730],[0, 507857301654688965810057058793495792719409, 0, -2035304208528384672210203669967153016204272, 0, -145413915949578509673259141264193674024494, 0, 1811438509065370584933875576588905436204207, 0, -371355464057324433225205349964865766934047],Seed.den,Seed.denP⟩, ⟨[0, -2132749876771296615549398921000635658, 0, 8565658338483940927609686731622370457, 0, 183954030286058861107831074931427012, 0, -13310065361580137084414609757222037348, 0, 6362988949831870487418432650447725132, 0, -95824200997935248083445578531508185],[823627532451327967040628201115840059, 0, -73251909718712374488137113520672910, 0, -11785615211884895719160852826350589234, 0, 8700761257294711023803037292439681017, 0, 2878206896280251156922922209703631698, 0, -1395505815970444446616614838028943511],Seed.den,Seed.denP⟩, ⟨[-3149370936833258801106351859995, 0, -589592309995323504427571106306, 0, 53182566061391974348941853153974, 0, -54892346675104780580187432315207, 0, -17431259372116161951587324455304, 0, 24125548998515314824006346533699, 0, -2936968655398229781550707355656],[0, 9004918527442202373696157468987, 0, -27546985979699295747095103679008, 0, -28201975508480699768413266687276, 0, 53471045484679261184635790402685, 0, -6952609641734450961219671181796, 0, -2983797723717476586654449515505],Seed.den,Seed.denP⟩, ⟨[0, -37605938963027192076664500, 0, 117460696468050211314664822, 0, 117860292542497780888010838, 0, -340665231621896631058610930, 0, 100480840822548242155841338, 0, 47641043636297345591673508, 0, -12392074643794518508988016],[12891968787420997364148244, 0, 17125316789634575932026476, 0, -222209774409062300436453489, 0, 78841388523466100231323092, 0, 169705724003375526551374449, 0, -67461579333275264874071652, 0, -1048306600985958786885992],Seed.den,Seed.denP⟩, ⟨[-50918383824712479161, 0, -75070340595384646625, 0, 982214189724929627495, 0, -576983882338205675679, 0, -1028808525193225069365, 0, 778740355474160175497],[0, 158047385512965943530, 0, -355195375478893675356, 0, -852792580790118006132, 0, 1062534649471502395513, 0, 174472022153850283162, 0, -256057675837928831045],Seed.den,Seed.denP⟩], [⟨[733597564995573643779398909130764800803863083116274023754643309582971777567275723153510231075455],[],Seed.den,Seed.denP⟩, ⟨[0, 4000812838824839550443810993998898728201784624671981089628356130379210502076274804683865368],[],Seed.den,Seed.denP⟩, ⟨[-5741157009359289893965588400546220831109206142093693719215664283199611608564996563465, 0, 11175206055693804211323866848391438813889212580692593626527387811984146601017395107420],[0, -4792849936188654257754330421375862246316074616079098374871350802507353981340060637285],Seed.den,Seed.denP⟩, ⟨[0, -8292384586692438500498608182817742668019834808958645680279065898141473864447931, 0, 19316407897687335136050001936774980235932125567713133402856680848035251868581220],[7212876122078842379940825183155178609479552999163837036131013902830188420562531, 0, -28851504488315369519763300732620714437918211996655348144524055611320753682250068],Seed.den,Seed.denP⟩, ⟨[-41820891667899075077808582544561304094069473387779525848418170003761500929, 0, 84378279399494768649174989202342417689056128903084053495001741874287091486, 0, -4649764980683212349706014741102100973205118139331852957403874743157059569],[0, 26485251547372885070675657591475824764053798791157709258749585793583766825, 0, -97510038918727754208656317059114974463512469253569874166452309553996526249],Seed.den,Seed.denP⟩, ⟨[0, -198963874095298550005360484217835711808974404025683330171445677783564, 0, 505254911976626835485206105057493188668901070845698438249933460521949, 0, -178099212662435093598043480439082723605497928653813147586076840433527],[64039208482419380513623643804932669994224226923064527337424649341463, 0, -153113194386880485505825667124432986757434813030576452992205223667795, 0, -206087279085594073097337816190595386438924189323363312714986747395029],Seed.den,Seed.denP⟩, ⟨[-441550985374798232690930352324019632393636185394842912077236772, 0, 326665809085285230720174411743263335895652824778952876204506923, 0, 1301905227891029101975028468787585853053697999259860155084658493, 0, -744230337702390735280655011927826527773537221629473590096323383],[0, 580602972151541678132755393675226189496233679479630573869477853, 0, -1537203821908640060519411366294327857309950279225423487411981514, 0, -134585296960426355943758161724348675197018134082651851297731850],Seed.den,Seed.denP⟩, ⟨[0, -3062860713526727329901572598934086443638117749735809156131, 0, 6641864629664474410506937086170860519685445377085112968050, 0, -8449338854969055792738344363386464798604983443293986194, 0, -1828012454462614465707631968514448773596377406760022798751],[678634467213943334412287492256029419797283257359808692357, 0, 201678342403960803477464835590662692179743873643652047924, 0, -6469309906150228436659602972062424609862986382377483072759, 0, 1019003973809216247050197380532582187400372121938735073976],Seed.den,Seed.denP⟩, ⟨[-5681434240187748030521629807466129223230058255846251, 0, -2764262817345218200360870963016527381104513199044087, 0, 32192932163964478171721076047093158649485530622306478, 0, -15510785645287955066109326717824680869158775368362306, 0, -2087045870753427725508832377536128873039007782863631],[0, 9280454803867419576451467680810487577483941234729106, 0, -17188277069238237502335276047363202962597333595529506, 0, -15016097778079838414529987777700002539396438762616249, 0, 5386775244592971527998375574897387593028627187596341],Seed.den,Seed.denP⟩, ⟨[0, -46632025210265197788206045307443900504807526594, 0, 74758068450247792175754250512399608163666462346, 0, 69043483864082984389772392005222188965287238068, 0, -75940796127244657713421014507862871314408237533, 0, 5104654620851210547531125481222282233477050229],[8124947965303009148810453719684842102232116294, 0, 25251593006983088053720814987161869095880826380, 0, -120259590003520936432100426217051194235586120211, 0, -2941935224126384142719807129557029268297642514, 0, 15075496645050690796285819294221400042636864871],Seed.den,Seed.denP⟩, ⟨[-82678467825719629804915362414527964142486, 0, -113735904716997542756162986682940606848250, 0, 567068367187017118542312415077646626727072, 0, -109249973036606908174274692598567034535211, 0, -204212357800372642941522316012661921907079, 0, 37427439669598831211529049080529371711014],[0, 145570464669922100997772773469533235211435, 0, -158869925388183177562846719620035769262760, 0, -447143353271850334705486283899525725102941, 0, 143766200483778423568075398000172877043644, 0, 22727117316989447880311063596581392824145],Seed.den,Seed.denP⟩, ⟨[0, -735884988217459176381749909380846039, 0, 768404691783986169499903084165193748, 0, 2043226356106452983226867657750595864, 0, -1554870012046665461719827946647882882, 0, -212683773803250641617199505621275249, 0, 118886888254749640854516830734632141],[106244282096489885031846429866199412, 0, 617544136925811020691315167551501128, 0, -1884842657912618109576739724164990938, 0, -813410652844535359438832213718870178, 0, 718319066661248849777748888893017049, 0, -18538076487267913719335787227867021],Seed.den,Seed.denP⟩, ⟨[-1305132938022580427313304125279, 0, -2556034646076781234842751714178, 0, 8954117236249956466975086563480, 0, 2114556828225945924216927822458, 0, -6828480357281376205121148342411, 0, 961373835245491287793790920439, 0, 216399353565101866030138162048],[0, 2340797640951368827785816692826, 0, -997383705070848746357150499211, 0, -9639011794930565079063025512801, 0, 1446515878399187415266986142817, 0, 1993312110564696123018589139949, 0, -249572248071984802062486728402],Seed.den,Seed.denP⟩, ⟨[0, -12087498160272745620684872, 0, 6825937289571440915938911, 0, 43866939377192956180427983, 0, -21160172768511123554498665, 0, -16575389847893051481886906, 0, 6396903963474761830777137, 0, 10390441745788710520860],[1482358537037342798601107, 0, 12467452863985033389205600, 0, -27485000662730897972671230, 0, -28205944823626602859708720, 0, 17663050844603006057798595, 0, 2517201354876403580203634, 0, -906082078463687688390043],Seed.den,Seed.denP⟩, ⟨[-21791397098909779336, 0, -50696900809608718116, 0, 135952021387748260461, 0, 103891274544446230993, 0, -153446057946691153205],[0, 38849821681015267992, 0, 4863639127870585349, 0, -181847965105254053111],Seed.den,Seed.denP⟩], [⟨[834921738433219993267256142582078974483383978320167996642757809737350850544815022137942131725531],[],Seed.den,Seed.denP⟩, ⟨[0, 4558743378772446696966014841128510197172812323082246720124335844168974719043334867723931436],[-3482117254358826682032270433938486280665062097170355344157880712365690500845050053383356332],Seed.den,Seed.denP⟩, ⟨[-6950493730682429376022416290396857896707127879492016755697733871058953481841850646151, 0, 9213310696143522581835470980928287592558098832348741484504679639992379712913636584961],[0, -25373691074517855232777226426984583258431285806061531672245722489554473238816826042736],Seed.den,Seed.denP⟩, ⟨[0, 21247551540805082266640139386325144967365102100558077295248197263292530131704902, 0, -23249290391763118540521848804666254940401698181099292412879765750438664525276472],[29745160763380587467334726381329236921873929327722842777324099545827738095264999, 0, -101043165258192079016114091657948097248477811741660195417122951444873391095957835],Seed.den,Seed.denP⟩, ⟨[-69997020639032021219115959384148171744806542738860614907694183670200723970, 0, 331493440201986626046050884020854032941233766653817426154552536436020350074, 0, -259000302127651165835387536260219274240809783537426779012068897715027827993],[0, 16474458931820269026823670239019446422476335756392497819371136264184112862, 0, -243922401956667962204107094920687427934124721128673877198445558974116818530],Seed.den,Seed.denP⟩, ⟨[0, -242508008152840399763777485635761179558092893089364256355869045330749, 0, 1335750643835787577301433757506466666073271921410849859219453749927838, 0, -1126269646984745591571409382930798357923133471385779662940583110485964],[269461437955323943110561797708117660773147371747087333255494015659883, 0, -891483753091418424293595527149838709839760289633373465425568641820984, 0, -170758594796022870056656493700589567999860603045452803760707822425104],Seed.den,Seed.denP⟩, ⟨[-783810049768137608203773042660696196922905552679704817465022741, 0, 2521142745727950823247370842479769327211858799729081260176494117, 0, 1260456820144812340812185157183696562293019147537346650308037624, 0, -3110426340976509568287660718104203958472990184171104700072957583],[0, 1333713065475110193064161973707227941641899577222176455698393055, 0, -5775450409382296527310118191622195432087003185558810827592961352, 0, 1576870777233709079707348042873724335212857264113310797584337924],Seed.den,Seed.denP⟩, ⟨[0, -5782856658392880871760547841158933355777904068535958128523, 0, 24086621139695278645830616691418655206860121914462497930522, 0, -14348681923640391573600991412017353235056397422560370515702, 0, -4682056706666125806044877575391593659469336594646132990025],[3067972078326247811941782907027426848973255691544232745105, 0, -4879980702236771380691521379204392387521304893993667916550, 0, -18025567417917054551133499128005349510347691076936433418954, 0, 9240958331576120796147795197043461224312072346054814541183],Seed.den,Seed.denP⟩, ⟨[-10004384979588951072002369024709025278227051926861241, 0, 11424413099938914005351807655901830912465903102409796, 0, 86470554506563148757162678412185821256365979349172215, 0, -95923200954885454467072966115435920264794170252827672, 0, 5239616297141809876813220496072943553997074521045268],[0, 24873365552291394334846821606928722621380363241456649, 0, -80409876968858195757940323618377506463221221887803586, 0, -14353058595008613824220550819138982926594204749175761, 0, 29683024712730903274911081560024440955319268092061625],Seed.den,Seed.denP⟩, ⟨[0, -100278522534344455737290855743469015464441017615, 0, 322368906938064243211865514922219969424908863347, 0, 27443599363382257049791721338559930221404586641, 0, -326877415914564374261229388767038226510509825727, 0, 63640853315253330164707563428787303362585826971],[40119955109472841969627042835688850091775189883, 0, 9171564416498386437904250458676096928295938514, 0, -428293132638206519971929000387149065118678363681, 0, 165606030236841159473933094904910953990759507220, 0, 58475232995145396640131625225218826741401840007],Seed.den,Seed.denP⟩, ⟨[-141496304100739114050074354241641751180591, 0, -93366051822359138942165451782964727943508, 0, 1891851699842841828151806463842980012090306, 0, -1389239494206741193077636813113143100309989, 0, -566604551906465655796146292716452409416989, 0, 244370935891334606578993124786928153975539],[0, 414266488129844453243271345031882979877330, 0, -964320139103222681516435276880034592677057, 0, -1144658773970664088246582935494617329794907, 0, 1065101240799628006577649529667203669097676, 0, 20193694830662223806787643925490318193751],Seed.den,Seed.denP⟩, ⟨[0, -1670869591313363385147093906212835254, 0, 3945355264659946576641117472469608303, 0, 4667667917975876783366058724978485143, 0, -8497204285169653354590862950187322669, 0, 730304291603177662930091891337540964, 0, 575625955456652434811563331735229925],[579214893256217964230252695265116236, 0, 1007413862939298847171675514660861555, 0, -7657651395360740202734544723807932407, 0, 372099856307930009170117730747456596, 0, 3657331848498700674875463791078887709, 0, -380964362183542088157821094916468658],Seed.den,Seed.denP⟩, ⟨[-2160458258628290163500062774849, 0, -4398958587189188162204246790399, 0, 33257566096880263099474253682826, 0, -10027507482986858051169511474641, 0, -27809474448142869655750870525201, 0, 9530110112182027647503666725827, 0, 596153496028606824632420464940],[0, 6873282170703564391703240883041, 0, -10594651604662433412752073884807, 0, -31245508254603709628949781551865, 0, 19855826671386865592409891401361, 0, 7148184278510021839695433939727, 0, -1837556339061499304819497035959],Seed.den,Seed.denP⟩, ⟨[0, -28128690548968969523964617, 0, 45994519691861654153829173, 0, 130223285647403698372664942, 0, -150586302589718209906748943, 0, -39127534996646496113570469, 0, 39012777732565488801732956, 0, -1912167240272718937977694],[8987739745145816114358593, 0, 25959274011417813486917125, 0, -123520308462780017177403412, 0, -52843859630052177877975432, 0, 108265923045947688844033210, 0, -1730637224434853207270413, 0, -5031266822529405594870490],Seed.den,Seed.denP⟩, ⟨[-34922219188603246763, 0, -106179287708702977693, 0, 542192632159712808647, 0, 105508320043936577890, 0, -744977983057340291830, 0, 138067927418769270070],[0, 116325397875516667575, 0, -103082147550801259568, 0, -662354902697651763142, 0, 227215644349464541089, 0, 342117600625663055981],Seed.den,Seed.denP⟩]]
def V : PV := ![[⟨[0, -360758061956580658185273721472667901378043027761902549984641035225818180582937833395583397675364],[-142685783919677808476161306207345416421899909539446390691634567980772214775679022777608942450855],Seed.den,Seed.denP⟩, ⟨[391629950084139388196913084125908753509703757983400014521701416973909550173496045867931645, 0, -1254132681782611386393441209228778768765944970945503909077686848652852302516526136893513813],[0, 1171915233213386518606692615191939561527222081507747390032956234762545860417294106553895880],Seed.den,Seed.denP⟩, ⟨[0, -2008978154266041101363776892033721107910993599054945648532298774275721627561121422414, 0, 80863543413636465169269418346104647109603749072521770390208261329833094376607177874],[-1891566280436720314136342942997955235750420217086806011565680183535113594919744763607, 0, 6337417032458341799111865419124700197028640195377046502375336244870388608037422582217],Seed.den,Seed.denP⟩, ⟨[5693712994375865346691507692374935070466120682876826996687081376430411761387941, 0, -28623214558318414587888991038511941147538327158729619513934171546602355287565078, 0, 16070177858282231649405933000703370780530174975421162771980324108245643227028114],[0, 3382910267759141375080460337875600297275507580383579713729787065444852593178775, 0, 15934606110394299728583964956411962913497132462913384509298548640987231311531077],Seed.den,Seed.denP⟩, ⟨[0, 578160109809431913155923407173476752989590121690561080108390865455353393, 0, -105174756001057278099142841667943805813969893591842647141537760269083505826, 0, 77754451030573608800271564051951848030400985940742109099450291760544519136],[-28320337003412638380377004173357770096431062554408988728276855684649038587, 0, 91209587465338199632585993592100744588182253718534900967810126149517609496, 0, 1363524676337327443917961045593111599702282745694724975257130887206412523],Seed.den,Seed.denP⟩, ⟨[86732873402332583950375770797315399009437845407347400918458614089886, 0, -359350260429075649803376556895215617721916708652440459198543460693077, 0, -15462317447852499880428641985759476643886267399614218676624286344456, 0, 191653876313551602763138583246853285277253493276243437907406076459116],[0, -25906870887487145969065561602808670646920068794065646152720593668830, 0, 525270412872239041086192941308305940254403755133586942851909935090313, 0, -173911901671919176625210213893574304750482500863431732666667775805225],Seed.den,Seed.denP⟩, ⟨[0, 188007755403206359695899174735014441892479196456483849830834498, 0, -2468254160191657928023897469662783364297756857064193234968204054, 0, 1769530733894886309393801212366844249435869553060112311273877351, 0, 72654940317432739163118275569449520868134637421788242377878510],[-460458534206233654040974849153352001665971985017963659595217844, 0, 1025828559906286122951731931301390492390043541148333681735479607, 0, 1354433080572651221890665094532477026938497937958587000832992509, 0, -837247932515704275311361098482637592207688753719708907845998536],Seed.den,Seed.denP⟩], [⟨[0, -547851544891676238816862875300793318366308104249480376713818986384773412312286144916402836142653],[-2522974496027785365326073261372413241438190484324860302107592550069821286949848374976885105998063],Seed.den,Seed.denP⟩, ⟨[10372765485804338501989990682204196589650496523863293303554783838348325722830241811185868580, 0, -20275209803661560699844267009974420483297798750464040491732279634885188745147810539909401670],[0, -14955468248785481660220088035454532183621144579355670634774105084080567570484489335233019969],Seed.den,Seed.denP⟩, ⟨[0, 104242338085635022055356452206416973917141581220246151634015673198409889405824950518825, 0, -152915596474906125048290052292661609725461226071150971609834691969842860443274870585885],[-5619211403144071373373467449073437271226959907949509004447812560123244408448266622650, 0, 11779956608820359060857663932200963088854118265113579411110519856212450127288771095154],Seed.den,Seed.denP⟩, ⟨[3627676293311227762742307094602772392600573909992647354032251799511295170429204, 0, 375890824076870498156803234694919593961513380187692022538633850980895178791044894, 0, -529780914289508384970680558514972979150675612881594190715034839268012639005094242],[0, -337107492864427196888023093552808982650628658383366705775708110495621821912262243, 0, 532524793516140964427903358722165358600071009350029756477883472593549350291801914],Seed.den,Seed.denP⟩, ⟨[0, 1109048693232230093365742270596352126064123139878217267189093031239090408258, 0, -1475812322250378474598868318720354691820610138038393256451605858733339013134, 0, -234544355740800105320076319215157661117588635162273846489827972158253054758],[97043314388045693333410738879659346949723870512811021278678712060896451719, 0, -2314696251216247745980025950400178387823394854648706587540176497946242445689, 0, 3234736376462405341753697498769832133304805157922913096960540056082503484501],Seed.den,Seed.denP⟩, ⟨[-340728121477102228859177622751082485219992778332575036200529578770685, 0, 11423846986795894415995161075606589510073135469298503744799080215185549, 0, -21041819243993438509020320508762862946923991688244382259025941992346592, 0, 7677573227670170458281049254575672382420306863551214941885904365672298],[0, -3041308478759677332873567037333394120293872605351000037427219828002482, 0, -2242990705130699067987096003386721225059077390348252522433440624055072, 0, 10364525833318670211323425362641567755178564534332710203183411682715151],Seed.den,Seed.denP⟩, ⟨[0, 9462822195620766636402728528811570657520404797980274885957778898, 0, 29445131579707954924780499724460643305551503095363040427369598602, 0, -95528565737410296135554443477502142499770511253341043333330806070, 0, 47217577490230280950857707251261307808246941723696777868492510700],[2036906187306834944266557760450179217332371075163801149825405577, 0, -45535647603291275302063838311273469455582228388293963306685528093, 0, 56170212200232474164916792960966289880686671942696019583817378376, 0, 10740570932837302036951191099159181773809156509866752990662060494],Seed.den,Seed.denP⟩], [⟨[0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026904],[-1470050264893655306658679841671785453003400781212969789386167987248556151536952103689280181978975],Seed.den,Seed.denP⟩, ⟨[-796998605611797893645184016165352898055746460898839245969682226367084217033643044339308485, 0, 2064318379170712091426082386764678492114687219060224607316652494545631134579959171140952483],[0, -10608326564376730476432976840301083862607583110314604613736546988044310241864516555493079584],Seed.den,Seed.denP⟩, ⟨[0, 12989284530148653697500820908400633910289062853122685275363671880789637787265337731456, 0, -17319046040198204930001094544534178547052083804163580367151562507719517049687110458807],[-244337673793068788758420279943118052978066536329901540348298937085129985140097790270, 0, -42926973098736524963952988739617159817247347907206899392143029682185010760936660352743],Seed.den,Seed.denP⟩, ⟨[-28588868603180824111336368864025217758561744323628123318491825919860691651213018, 0, 155611764232050599538007177364765915086986630129306967370099301182821359449416878, 0, -147964355729692219643929204031361676594358261955342987453391679937900762276203513],[0, -59614642800208936574444890775590664474333616419861901180591621142634849547781789, 0, -90656228451631403371992393599402746614086532848510011757773899376853766696936715],Seed.den,Seed.denP⟩, ⟨[0, -8432026826467449710858823717823577543403915675621080513612066111982416774, 0, 512242844211819797628996199597225134236748604229747363550413687624196136398, 0, -601200170131835837617421321568152437014652059994703107438717119370646778162],[-13043858708971384455800332470712205942192224516443775980776883857672836141, 0, -683921258918448380630803177205526333275192872567062856435006896162451539765, 0, 69645241993548181592726182619136790669262768580748005242808216343429462764],Seed.den,Seed.denP⟩, ⟨[-450244250337072903175265984755852280637058864355096923869116167474354, 0, 1998514378595720325268807747389889077071132445366360862626895692065356, 0, -649766526395424654108003159934754073741771413897900716915947890300342, 0, -1412829133131716676986237831719913727087565362930848462749793682873910],[0, -383503181235503569729796748526597920763709756719701141878303409375354, 0, -3437068368086202811945844531607129340932395019021938052718943442958441, 0, 1438913660958996661286007686537694742623257490917323654140768718091680],Seed.den,Seed.denP⟩, ⟨[0, -1456510850522847862621393737572503456324710841265852991659815896, 0, 14038462573342277821642242767773647874048450922614811998718417405, 0, -14010489015835191311502611281075691081068275305362968544240062962, 0, -577427098673126279170114354441920957337518235142218360776921493],[-472047075673524837717439332407209528186002931767052609676564687, 0, -8417255161348570961580396925425268331056091773435543482447270859, 0, -7895288200448156054740061077504888308037225185561928381462792131, 0, 6484662045492411467575418897185665881043608624926756675889100919],Seed.den,Seed.denP⟩], [⟨[0, -140007552453527298401150590681707868872979727836543627648862872963083595018779972659632326384953],[-2545407539957985494249949727351044426496501294905128746626804832519627353293730860897314487528186],Seed.den,Seed.denP⟩, ⟨[7255556618678175730302108892235756344583359326999773014441907446158846333606987183444905971, 0, -14040792069409235156468503430037539993163524356736999913506526850506229966701301284427476425],[0, -19454907026024495074849169764893398110115602555658216015819457541967822781275689213937760018],Seed.den,Seed.denP⟩, ⟨[0, 85787585405122608831192805488731195072029839834855196177061528632075232912804276882758, 0, -128814690288577270521680621848750668843481918399606575088105007614424278366251669956604],[6834169351835360904345595638179170048671795499600507320599392536336773728370778763679, 0, -50138966094823596965061247502615933970991770353131874065574060418279616954199043446590],Seed.den,Seed.denP⟩, ⟨[-12383310403636392822623061344638283226587012705240769459657624724850245641298654, 0, 473918005317253225327094796366296137876422368810580491394819854145279463205674669, 0, -617453021290492720649512522996190423605192059762357349856595614152658540798835552],[0, -182192119978927835321736049068596623429524209961894219044017612962820658479193612, 0, 136793263074821463917822529536430682816151976575228780042615194567300212632002585],Seed.den,Seed.denP⟩, ⟨[0, 559993636413581077782835608774106107954880696064290080644814268242386845373, 0, 495074507678562170340413999506802393405970158081797323016213443842397678175, 0, -1721266927475243162718005839968590346542938120392727189905590011811336347498],[139812360644632472574565231995508571726893359647570868562584885029764977348, 0, -1918622482229143779283608173033984302055888524410316006597716139688778599946, 0, 1855765887978592086051991460840380459761715437014544795028286640538686541365],Seed.den,Seed.denP⟩, ⟨[-325011351016374083351789906993993237184115896071683500277425178423608, 0, 8104571161809039223855113620801003602124418363472401401069741445988968, 0, -9277272968144295006302108523316701494929867947500288884828962318688335, 0, -1188279085957594315434359912179014862050902926215974245008700196783664],[0, -979725065404682465562817793332951042258647641808326474975849972561690, 0, -6934303191106988678722812625081380675235902770615594373349325332255030, 0, 9222156733817144472296954082690627492535980277061089513428627376801166],Seed.den,Seed.denP⟩, ⟨[0, 3157633790351407630851492939249919286780511777399143882564591920, 0, 39189284673572594849337039509041754569855557430284479163325264442, 0, -69422957526384058079225428222966320107463695580880279924378127235, 0, 15576413660498764092677384130535583140018881800134405113051729702],[1992434590176801846107784823720017278228319066547457353837605079, 0, -27367622727353369842631693021479537925632357407734314890490044258, 0, 5661008331115356097195491267215347398968519588320597935704543361, 0, 28210947070285049918934551112175448127946397829315735894198944393],Seed.den,Seed.denP⟩]]
def w : Poly := [Harm.lit (1188783044677366860137247192644599791976530618504417745577869974162092975835222277171844587334610) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-3549361444682697055997532937641682465973502600874905171121074170802249953449393088278) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-24245450653938732012714044062503718343735252247256453218536065848341887025) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-289481461370598074692247420226462587022838993098275695670126270) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-4185542434974899948880209299774186553050341053099277) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-66791038809847463085921469060724382367355) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-1131816449075208725867267599698) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (-19969103890832994985) Seed.den Seed.denP]
def sigma : Poly := [Harm.lit (0) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (3961555750626097210344306733731167418254200127083985897574328262877136894695718980202) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (29217230096068706937309816066321304644304039979951584562103571866706189601) Seed.den Seed.denP, Harm.lit (0) Seed.den Seed.denP, Harm.lit (318295951583171911261488344065969984156711321665613091286665813) Seed.den Seed.denP]
def gap : ℕ := 442705111074770298010020139512823125574912671284143555293866110358105894
def dropH : Harm := Harm.lit gap Seed.den Seed.denP
def hN : Poly := [Seed.hH + dropH * Harm.lit 10075180526000000000 10978954739094993, Harm.lit 0 1,
  -(dropH * Harm.lit 40000000000 1 * Harm.lit 10075180526000000000 10978954739094993)]
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul
def K (X : PV) := [Seed.kH] ⊠ X 1 ⊞ X 2 ⊞ [Seed.mH] ⊠ X 3
def field (X : PV) : PV :=
  ![X 0 ⊠ ([Harm.lit 1 1] ⊟ X 0 ⊟ K X),
    [Seed.gH] ⊠ X 3 ⊠ X 0 ⊟ ([Seed.dH] ⊞ X 2) ⊠ X 1,
    [Seed.eH] ⊠ (X 1 ⊟ X 2), [Seed.fH] ⊠ (X 1 ⊟ X 3) ⊞ hN]
def J (X Y : PV) : PV :=
  ![Y 0 ⊠ ([Harm.lit 1 1] ⊟ X 0 ⊟ K X) ⊟ X 0 ⊠ (Y 0 ⊞ K Y),
    [Seed.gH] ⊠ (Y 3 ⊠ X 0 ⊞ X 3 ⊠ Y 0) ⊟ ([Seed.dH] ⊞ X 2) ⊠ Y 1 ⊟ Y 2 ⊠ X 1,
    [Seed.eH] ⊠ (Y 1 ⊟ Y 2), [Seed.fH] ⊠ (Y 1 ⊟ Y 3)]
def S : PV := fun i => [Seed.S i]
def W : PV := fun i => [Seed.W i]
def R₀ (i : Fin 4) := field P i ⊟ w ⊠ dot (P i)
def R₁ (i : Fin 4) := J P V i ⊟ w ⊠ dot (V i) ⊞ sigma ⊠ V i
def R₂ (i : Fin 4) := J P S i ⊞ [Seed.muH] ⊠ S i
def R₃ (i : Fin 4) := J P W i ⊞ [Seed.nuH] ⊠ W i
def col : Fin 4 → PV := ![fun i => [Seed.rhoI * Harm.lit 1 200000] ⊠ dot (P i).tail, V, S, W]
def approx (i j : Fin 4) : Poly :=
  [Seed.L i 0] ⊠ col j 0 ⊞ [Seed.L i 1] ⊠ col j 1 ⊞ [Seed.L i 2] ⊠ col j 2 ⊞
    [Seed.L i 3] ⊠ col j 3 ⊟ [if i=j then Harm.lit 1 1 else Harm.lit 0 1]
end AGlob.Entry.Rotor.Family.Big

namespace AGlob.Entry.Rotor.Family.Big
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
def rate (s : ℝ) := target - (gap:ℝ)/Seed.den * (40000000000*s^2-1)
def view (s t : ℝ) (p : PV) : Pt := fun i => ev s t (p i)
def frame (s : ℝ) : Frame := { Seed.model with
  r := 200000*s*Seed.model.r
  w := ev s 0 w
  σ := ev s 0 sigma
  P := fun t => view s t P
  V := fun t => view s t V
  D := fun t i => ev s t (dot (P i))
  E := fun t i => ev s t (dot (V i)) }
variable (s t : ℝ)
attribute [-simp] emul
@[simp] theorem pmul (p q : Poly) : ev s t (mul p q) = ev s t p * ev s t q := by rw [emul,mul_comm]
@[simp] theorem single (a : Harm) : ev s t [a] = a.ev t := by simp [ev]
theorem omega : ev s t w = (frame s).w := by simp only [frame,w,ev,Harm.ev_lit]
theorem sig : ev s t sigma = (frame s).σ := by simp only [frame,sigma,ev,Harm.ev_lit]
theorem force : ev s t hN = rate s/mm := by
  have inv : ((10075180526000000000:ℝ)/10978954739094993) = mm⁻¹ :=
    by norm_num [mm,kk,ee,gg,dd,ff]
  simp only [hN,Harm.ev_add,ev,Seed.h_eq,dropH,Harm.ev_neg,Harm.ev_mul,Harm.ev_lit,rate]
  push_cast
  rw [inv]
  ring
theorem field_eq (i : Fin 4) : ev s t (field P i) = flow (rate s) (view s t P) i := by
  fin_cases i <;> simp [field,flow,K,kon,view,Seed.k_eq,Seed.m_eq,Seed.g_eq,Seed.d_eq,
    Seed.e_eq,Seed.f_eq,force]
theorem jac_eq (Y : PV) (i : Fin 4) : ev s t (J P Y i) = jac (view s t P) (view s t Y) i := by
  fin_cases i <;> simp [J,jac,K,kon,view,Seed.k_eq,Seed.m_eq,Seed.g_eq,Seed.d_eq,Seed.e_eq,Seed.f_eq]
theorem s_eq : view s t S = Seed.model.S := by
  funext i
  rw [view,S,single]
  exact congrFun (Seed.S_eq t) i
theorem w_eq : view s t W = Seed.model.W := by
  funext i
  rw [view,W,single]
  exact congrFun (Seed.W_eq t) i
theorem r0 (i : Fin 4) : ev s t (R₀ i) = (frame s).r0 (rate s) t i := by
  rw [R₀,esub,field_eq,pmul,omega]; rfl
theorem r1 (i : Fin 4) : ev s t (R₁ i) = (frame s).r1 t i := by
  rw [R₁,eadd,esub,jac_eq,pmul,omega,pmul,sig]; rfl
theorem r2 (i : Fin 4) : ev s t (R₂ i) = (frame s).r2 t i := by
  rw [R₂,eadd,jac_eq,pmul,single,Seed.mu_eq]
  change _ + Seed.model.μ * view s t S i = _
  rw [s_eq]; rfl
theorem r3 (i : Fin 4) : ev s t (R₃ i) = (frame s).r3 t i := by
  rw [R₃,eadd,jac_eq,pmul,single,Seed.nu_eq]
  change _ + Seed.model.ν * view s t W i = _
  rw [w_eq]; rfl
theorem splitD (i : Fin 4) :
    ev s t (dot (P i)) = s * ev s t (dot (P i).tail) := by
  have aux (n : ℤ) (q : Poly) : ev s t (dot (Harm.lit n Seed.den Seed.denP :: q)) =
      s * ev s t (dot q) := by
    simp [dot,ev,Harm.lit,Harm.dot,Harm.ev,deriv,val,plus,scale]
  fin_cases i <;> exact aux _ _

theorem col_eq (hs : 0 < s) (j i : Fin 4) : ev s t (col j i) = (frame s).core t j i := by
  fin_cases j
  · change ev s t (mul [Seed.rhoI * Harm.lit 1 200000] (dot (P i).tail)) = _
    rw [pmul,single,Harm.ev_mul,Seed.i_eq,Harm.ev_lit]
    change _ = (200000*s*Seed.model.r)⁻¹ * ev s t (dot (P i))
    rw [splitD]
    have hr := Seed.model_valid.rpos.ne'
    push_cast
    field_simp
  · rfl
  · exact congrFun (s_eq s t) i
  · exact congrFun (w_eq s t) i
theorem left (hs : 0 < s) (i j : Fin 4) :
    ev s t (approx i j) = row ((frame s).L t i) ((frame s).core t j) - (if i=j then 1 else 0) := by
  simp only [approx,esub,eadd,pmul,single,col_eq s t hs,row]
  split <;> simp [frame,Seed.model,Seed.evalV]
end
end AGlob.Entry.Rotor.Family.Big

namespace AGlob.Entry.Rotor.Family.Big
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

theorem chk_zero (i : Fin 4) : test (R₀ i) 1 (29*10^68) = true ∧ (R₀ i).length ≤ 29 := by
  fin_cases i <;> decide +kernel
theorem bd_zero {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (R₀ i)| ≤ 1/10^68 := by
  obtain ⟨ok,len⟩ := chk_zero i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_radial (i : Fin 4) : test (R₁ i) 1 (21*10^31) = true ∧ (R₁ i).length ≤ 21 := by
  fin_cases i <;> decide +kernel
theorem bd_radial {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (R₁ i)| ≤ 1/10^31 := by
  obtain ⟨ok,len⟩ := chk_radial i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_stabS (i : Fin 4) : test (R₂ i) 1 (15*4000) = true ∧ (R₂ i).length ≤ 15 := by
  fin_cases i <;> decide +kernel
theorem bd_stabS {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (R₂ i)| ≤ 1/4000 := by
  obtain ⟨ok,len⟩ := chk_stabS i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_stabW (i : Fin 4) : test (R₃ i) 1 (15*4000) = true ∧ (R₃ i).length ≤ 15 := by
  fin_cases i <;> decide +kernel
theorem bd_stabW {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (R₃ i)| ≤ 1/4000 := by
  obtain ⟨ok,len⟩ := chk_stabW i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_left (i j : Fin 4) : test (approx i j) 1 (15*100) = true ∧ (approx i j).length ≤ 15 := by
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem bd_left {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i j : Fin 4) : |ev s t (approx i j)| ≤ 1/100 := by
  obtain ⟨ok,len⟩ := chk_left i j
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_pos (i : Fin 4) : test (sub (P i) [Seed.P i]) 1 (15*100) = true ∧ (sub (P i) [Seed.P i]).length ≤ 15 := by
  fin_cases i <;> decide +kernel
theorem bd_pos {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (sub (P i) [Seed.P i])| ≤ 1/100 := by
  obtain ⟨ok,len⟩ := chk_pos i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_vel (i : Fin 4) : test (sub (V i) [Seed.V i]) 1 (15*100) = true ∧ (sub (V i) [Seed.V i]).length ≤ 15 := by
  fin_cases i <;> decide +kernel
theorem bd_vel {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (sub (V i) [Seed.V i])| ≤ 1/100 := by
  obtain ⟨ok,len⟩ := chk_vel i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_dv (i : Fin 4) : test (sub (dot (V i)) [(Seed.V i).dot]) 1 (15*100) = true ∧ (sub (dot (V i)) [(Seed.V i).dot]).length ≤ 15 := by
  fin_cases i <;> decide +kernel
theorem bd_dv {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (i : Fin 4) : |ev s t (sub (dot (V i)) [(Seed.V i).dot])| ≤ 1/100 := by
  obtain ⟨ok,len⟩ := chk_dv i
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_om  : test (sub w [Seed.wH]) 1 (15*100) = true ∧ (sub w [Seed.wH]).length ≤ 15 := by
  decide +kernel
theorem bd_om {s : ℝ} (hs : |s| ≤ 1) (t : ℝ)  : |ev s t (sub w [Seed.wH])| ≤ 1/100 := by
  obtain ⟨ok,len⟩ := chk_om 
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem chk_sig  : test (sub sigma.tail.tail [Harm.lit 4 (10^12)]) 1 (15*10^12) = true ∧ (sub sigma.tail.tail [Harm.lit 4 (10^12)]).length ≤ 15 := by
  decide +kernel
theorem bd_sig {s : ℝ} (hs : |s| ≤ 1) (t : ℝ)  : |ev s t (sub sigma.tail.tail [Harm.lit 4 (10^12)])| ≤ 1/10^12 := by
  obtain ⟨ok,len⟩ := chk_sig 
  apply (certify s t _ hs (by decide) ok len).trans
  norm_num
theorem origV (i : Fin 4) : (Seed.V i).small 5 1 := by fin_cases i <;> decide +kernel
theorem origD (i : Fin 4) : (Seed.V i).dot.small 5 1 := by fin_cases i <;> decide +kernel
end AGlob.Entry.Rotor.Family.Big
#print axioms AGlob.Entry.Rotor.Family.Big.bd_zero

namespace AGlob.Entry.Rotor.Family.Big
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Bio.oncolytic_virotherapy_abernathy_conjecture Set
noncomputable section

theorem origP (i : Fin 4) : (Seed.P i - Harm.lit 1 2).small 38 100 := by
  fin_cases i <;> decide +kernel

theorem valid {s : ℝ} (m : s ∈ Icc (1/400000:ℝ) 1) : (frame s).Valid (rate s) := by
  have pos : 0 < s := lt_of_lt_of_le (by norm_num) m.1
  have hs : |s| ≤ 1 := by rw [abs_of_pos pos]; exact m.2
  have o := bd_om hs 0
  have z := bd_sig hs 0
  rw [esub,single,Seed.w_eq,omega] at o
  rw [esub,single,Harm.ev_lit] at z
  norm_num at z
  have zs : (frame s).σ = s^2 * ev s 0 sigma.tail.tail := by
    change ev s 0 sigma = _
    simp only [sigma,List.tail_cons,ev,Harm.ev_lit]
    push_cast
    ring
  have om : 11/10 ≤ Seed.model.w ∧ Seed.model.w ≤ 15/10 := by
    norm_num [Seed.model,Seed.wNum,Seed.den]
  have sg : 3/10^12 ≤ ev s 0 sigma.tail.tail ∧ ev s 0 sigma.tail.tail ≤ 5/10^12 := by
    constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2]
  have rr : 2/10^11 ≤ Seed.model.r ∧ Seed.model.r ≤ 3/10^11 := by
    norm_num [Seed.model,Seed.rhoNum,Seed.den]
  have low : (1:ℝ)/160000000000 ≤ s^2 := by nlinarith only [m.1,sq_nonneg (s-1/400000)]
  have up : s^2 ≤ 1 := by nlinarith only [m.2,pos]
  have minS := mul_le_mul low sg.1 (by norm_num) (sq_nonneg _)
  have maxS := mul_le_mul up sg.2 (by linarith only [sg.1]) zero_le_one
  have base := Seed.model_valid
  refine {
    wp := by linarith only [om.1,(abs_le.mp o).1]
    wu := by linarith only [om.2,(abs_le.mp o).2]
    rp := by
      change _ ≤ 200000*s*Seed.model.r
      linarith only [mul_le_mul m.1 rr.1 (by norm_num) pos.le]
    ru := by
      change 200000*s*Seed.model.r ≤ _
      linarith only [mul_le_mul m.2 rr.2 base.rpos.le zero_le_one]
    sp := by linarith only [minS,zs]
    su := by linarith only [maxS,zs]
    mp := base.mp
    mu := base.mu
    np := base.np
    nu := base.nu
    pD := fun t => hasDerivAt_pi.mpr fun i => diff s t (P i)
    vE := fun t => hasDerivAt_pi.mpr fun i => diff s t (V i)
    dC := continuous_pi fun i => cont s (dot (P i))
    eC := continuous_pi fun i => cont s (dot (V i))
    pT := fun t => funext fun i => per s (P i) t
    vT := fun t => funext fun i => per s (V i) t
    positive := ?_
    Vb := ?_
    Eb := ?_
    Sb := base.Sb
    Wb := base.Wb
    Lb := base.Lb
    left := fun t i j => by rw [← left s t pos]; exact bd_left hs t i j
    residual := fun t => by apply by_coord; intro i; rw [← r0]; exact bd_zero hs t i
    radial := fun t => by apply by_coord; intro i; rw [← r1]; exact bd_radial hs t i
    stableS := fun t => by apply by_coord; intro i; rw [← r2]; exact bd_stabS hs t i
    stableW := fun t => by apply by_coord; intro i; rw [← r3]; exact bd_stabW hs t i }
  · intro t i
    have d := bd_pos hs t i
    rw [esub,single] at d
    have e := Harm.sound _ (origP i) (by decide) t
    norm_num [Harm.ev_sub] at e
    change 1/10 ≤ ev s t (P i)
    linarith only [(abs_le.mp d).1,(abs_le.mp e).1]
  · intro t
    apply by_coord
    intro i
    have d := bd_vel hs t i
    rw [esub,single] at d
    have e := Harm.sound _ (origV i) (by decide) t
    norm_num at e
    change |ev s t (V i)| ≤ 6
    linarith only [e,(abs_sub_abs_le_abs_sub _ _).trans d]
  · intro t
    apply by_coord
    intro i
    have d := bd_dv hs t i
    rw [esub,single] at d
    have e := Harm.sound _ (origD i) (by decide) t
    norm_num at e
    change |ev s t (dot (V i))| ≤ 6
    linarith only [e,(abs_sub_abs_le_abs_sub _ _).trans d]

theorem rate_cont : Continuous rate := by unfold rate; fun_prop


theorem finer : ∃ N₀, IsHopfThreshold N₀ ∧ target + 33/10^26 < N₀ := by
  have ha : 0 < blo := by norm_num [blo]
  have e : blo ≤ bhi := by norm_num [blo,bhi]
  have hy : ContinuousOn yb (Set.Icc blo bhi) :=
    (continuousOn_id.inv₀ (fun _ hx => (lt_of_lt_of_le ha hx.1).ne')).sub continuousOn_const
  have ht : ContinuousOn (fun b => yRH (yb b)) (Set.Icc blo bhi) := y_cont.comp_continuousOn hy
  obtain ⟨B,hB,hz⟩ := intermediate_value_Icc' e ht
    (show (0:ℝ) ∈ Set.Icc (yRH (yb bhi)) (yRH (yb blo)) from ⟨yhi_sign.le,ylo_sign.le⟩)
  have bp := ha.trans_le hB.1
  have bu := hB.2.trans_lt (show bhi < 1 by norm_num [bhi])
  have he := (y_zero bp).mp hz

  refine ⟨nw B,threshold_of_root bp bu he,?_⟩
  have b : bhi ≤ 1 := by norm_num [bhi]
  have ord : nw bhi ≤ nw B := by
    rcases hB.2.eq_or_lt with e|lt
    · rw [e]
    · exact (nw_anti bp.le lt b).le
  apply lt_of_lt_of_le _ ord
  norm_num [target,nw,bhi,lw,mm,kk,gg,ff,dd,ee]

theorem cover {n : ℝ} (hn : n ∈ Icc (target-177/10^16) (target+33/10^26)) :
    ∃ s ∈ Icc (1/400000:ℝ) 1, rate s = n := by
  apply intermediate_value_Icc' (by norm_num : (1/400000:ℝ) ≤ 1) rate_cont.continuousOn
  exact ⟨le_trans (by norm_num [rate,gap,Seed.den,target]) hn.1,
    hn.2.trans (by norm_num [rate,gap,Seed.den,target])⟩

theorem family_cycles :
    ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
      ∀ N ∈ Icc (target-177/10^16) (target+33/10^26), 0 < N ∧ N < N₀ ∧ LocalCycle N := by
  obtain ⟨N₀,H,lo⟩ := finer
  refine ⟨N₀,H,?_⟩
  intro N h
  have p := lt_of_lt_of_le (by norm_num [target] : 0 < target-177/10^16) h.1
  have q := h.2.trans_lt lo
  obtain ⟨s,hs,e⟩ := cover h
  have a := valid (s:=s) hs
  rw [e] at a
  exact ⟨p,q,a.local_cycle p (q.trans H.2.1)⟩
end
end AGlob.Entry.Rotor.Family.Big
#print axioms AGlob.Entry.Rotor.Family.Big.family_cycles
