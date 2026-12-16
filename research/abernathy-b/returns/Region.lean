import Cutoff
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
#print axioms AGlob.Entry.step_invariant
