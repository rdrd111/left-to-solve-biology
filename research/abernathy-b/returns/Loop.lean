import Units
import Mathlib.Algebra.Order.ToIntervalMod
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

/-- The diagonal loss coefficients may vary with the state. On the first
    interval of positivity they admit a finite common-in-time upper bound. -/
def loss (x : Pt) : Pt := ![x 0 + kon x-1,dd+x 2,ee,ff]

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
#print axioms AGlob.Entry.Walk.repeat_loop
#print axioms AGlob.Entry.orbit.positive_periodic
