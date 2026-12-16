import Bands
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def Band.mu (a : Band) : ℝ :=
  if a.l < 88500000 then 0.010 else if a.l < 95000000 then 0.04 else 0.085

theorem Band.mu_pos (a : Band) : 0 < a.mu := by
  unfold mu
  split_ifs <;> norm_num

def projA : Section →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def projS : Section →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def projJ : Section →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def Band.scale (a : Band) : Section →L[ℝ] Section :=
  projA.prod ((a.mu⁻¹ • projS).prod ((0.4 * a.mu)⁻¹ • projJ))

def Band.gauge (a : Band) (p q : Section) : ℝ := ‖a.scale (p - q)‖

theorem Band.scale_apply (a : Band) (v : Section) :
    a.scale v = (v.1,v.2.1 / a.mu, v.2.2 / (0.4*a.mu)) := by
  change (v.1,a.mu⁻¹ * v.2.1,(0.4*a.mu)⁻¹ * v.2.2) = _
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm a.mu⁻¹,mul_comm (0.4*a.mu)⁻¹]

theorem Band.gauge_pos (a : Band) {p q : Section} (h : p ≠ q) : 0 < a.gauge p q := by
  have hp := a.mu_pos
  apply norm_pos_iff.mpr
  rw [scale_apply]
  intro eq
  have e : p-q = 0 := by
    have e1 := congrArg Prod.fst eq
    refine Prod.ext e1 (Prod.ext ?_ ?_)
    · exact (div_eq_zero_iff.mp (show (p-q).2.1 / a.mu = 0 from
        congrArg (fun z : Section => z.2.1) eq)).resolve_right hp.ne'
    · exact (div_eq_zero_iff.mp (show (p-q).2.2 / (0.4*a.mu) = 0 from
        congrArg (fun z : Section => z.2.2) eq)).resolve_right (by positivity)
  exact h (sub_eq_zero.mp e)

/-- Bound for one row of the Jacobian in weights (1, μ, 0.4 μ).
    The final normalization is by the weight of the output coordinate. -/
def Band.row (a : Band) (F : Section →L[ℝ] ℝ) (w : ℝ) : Prop :=
  |F (1,0,0)| + a.mu*|F (0,1,0)| + 0.4*a.mu*|F (0,0,1)| ≤ 0.999998*w

def Band.rows (a : Band) (D : Section →L[ℝ] Section) : Prop :=
  a.row (projA.comp D) 1 ∧ a.row (projS.comp D) a.mu ∧ a.row (projJ.comp D) (0.4*a.mu)

theorem Band.row_bound {a : Band} {F : Section →L[ℝ] ℝ} {w : ℝ}
    (h : a.row F w) (v : Section) : |F v| ≤ 0.999998 * ‖a.scale v‖ * w := by
  have hp := a.mu_pos
  have hj : 0 < 0.4 * a.mu := by positivity
  let R := ‖a.scale v‖
  have sz : |v.1| ≤ R ∧ |v.2.1| / a.mu ≤ R ∧ |v.2.2| / (0.4*a.mu) ≤ R := by
    have hh : ‖a.scale v‖ ≤ R := le_rfl
    rw [scale_apply] at hh
    simpa only [norm_prod_le_iff,Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_of_pos hj] using hh
  have e : F v = v.1 * F (1,0,0) + v.2.1 * F (0,1,0) + v.2.2 * F (0,0,1) := by
    have split : v.1 • ((1,0,0) : Section) + v.2.1 • ((0,1,0) : Section) +
        v.2.2 • ((0,0,1) : Section) = v := by ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul] using (congrArg F split).symm
  rw [e]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul]
  have est := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right sz.1 (abs_nonneg (F (1,0,0))))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp sz.2.1) (abs_nonneg (F (0,1,0)))))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hj).mp sz.2.2) (abs_nonneg (F (0,0,1))))
  apply est.trans
  unfold row at h
  change _ ≤ 0.999998 * R * w
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ R from norm_nonneg _)]

theorem Band.deriv_bound {a : Band} {D : Section →L[ℝ] Section}
    (h : a.rows D) (v : Section) : ‖a.scale (D v)‖ ≤ 0.999998 * ‖a.scale v‖ := by
  have hp := a.mu_pos
  have hj : 0 < 0.4 * a.mu := by positivity
  rw [scale_apply]
  simp only [norm_prod_le_iff,Real.norm_eq_abs,abs_div,abs_of_pos hp,abs_of_pos hj]
  refine ⟨?_,(div_le_iff₀ hp).mpr (row_bound h.2.1 v),(div_le_iff₀ hj).mpr (row_bound h.2.2 v)⟩
  have e := row_bound h.1 v
  rw [mul_one] at e
  exact e

/-- On one convex panel the derivative tests imply the finite-difference
    estimate in the same weighted norm, including on the boundary. -/
theorem Band.panel_bound {a : Band} {K : Set Section} (cv : Convex ℝ K)
    {P : Section → Section} {D : Section → Section →L[ℝ] Section}
    (der : ∀ p ∈ K, HasFDerivWithinAt P (D p) K p)
    (test : ∀ p ∈ K, a.rows (D p)) {p q : Section} (hp : p ∈ K) (hq : q ∈ K) :
    a.gauge (P p) (P q) ≤ 0.999998 * a.gauge p q := by
  let z := fun t : ℝ => q + t • (p-q)
  have mem : MapsTo z (Icc 0 1) K := fun _ h => cv.add_smul_sub_mem hq hp h
  have dz (t : ℝ) : HasDerivAt z (p-q) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (p-q)).const_add q)
  have path (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun v => a.scale (P (z v))) (a.scale (D (z t) (p-q))) (Icc 0 1) t := by
    have d := (der _ (mem ht)).comp_hasDerivWithinAt t (dz t).hasDerivWithinAt mem
    exact a.scale.hasFDerivAt.comp_hasDerivWithinAt t d
  have est := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le path
    (fun t ht => deriv_bound (test _ (mem ht)) (p-q)) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have last : z 1 = p := by simp [z]
  have first : z 0 = q := by simp [z]
  rw [last,first,sub_zero,norm_one,mul_one,← map_sub] at est
  exact est
end
end AGlob.Entry
#print axioms AGlob.Entry.Band.deriv_bound
#print axioms AGlob.Entry.Band.panel_bound
