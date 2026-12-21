import LongStep
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {m : Mode} {b r M L D : ℝ} {z : ℝ → Pt}

theorem Bounds.global_error (c : Bounds (field m b r) z M L D)
    (dz : ∀ t, HasDerivAt z (field m b r (z t)) t)
    {h : ℝ} (hp : 0 < h) (hd : 2*D*h ≤ 1) (hl : (2*L+2)*h ≤ 1)
    (n : ℕ) (safe : envelope L D h (n*h) ≤ 1) :
    ‖z (n*h)-march (field m b r) (z 0) h n‖ < envelope L D h (n*h) := by
  have lp : 0 < L := by linarith [c.lip_pos]
  have dp : 0 < D := by linarith [c.coeff_pos]
  have cp : 0 < defect L D := by unfold defect; positivity
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,march,sub_self,norm_zero]
    unfold envelope
    positivity
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at safe ⊢
    have old : envelope L D h (n*h) ≤ 1 := by
      apply le_trans _ safe
      unfold envelope
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hp.le) (by positivity))
    have err := ih old
    have hx : ‖march (field m b r) (z 0) h n‖ ≤ M := by
      apply (norm_le_norm_sub_add _ (z (n*h))).trans
      rw [norm_sub_rev]
      linarith only [err,old,c.orbit (n*h)]
    exact c.one_step dz hx hp.le hd (by unfold envelope; positivity)
      ((add_lt_add_left err _).trans_le (envelope_step lp.le dp.le hp.le hl (by positivity)))

theorem Bounds.convergence (c : Bounds (field m b r) z M L D)
    (dz : ∀ t, HasDerivAt z (field m b r (z t)) t) {T : ℝ} (ht : 0 < T) :
    Tendsto (approximation (field m b r) (z 0) T) atTop (𝓝 (z T)) := by
  let h := fun n : ℕ => T/(n+1:ℝ)
  have sm : Tendsto h atTop (𝓝 0) := by
    simpa [h,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul T
  have bd (a : ℝ) : ∀ᶠ n in atTop, a*h n ≤ 1 := by
    have e : Tendsto (fun n => a*h n) atTop (𝓝 0) := by simpa using sm.const_mul a
    exact e.eventually (ge_mem_nhds zero_lt_one)
  have up : Tendsto (fun n => envelope L D (h n) T) atTop (𝓝 0) := by
    simpa [envelope] using (((sm.pow 2).const_mul (defect L D)).mul_const
      (Real.exp ((2*L+2)*T)))
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [bd (2*D),bd (2*L+2),up.eventually (ge_mem_nhds zero_lt_one),
    up.eventually (gt_mem_nhds hp)] with n hd hl safe small
  have hn : ((n+1:ℕ):ℝ)*h n = T := by
    unfold h
    rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  have err := c.global_error dz (show 0 < h n by unfold h; positivity) hd hl (n+1)
    (by rw [hn]; exact safe)
  rw [hn] at err
  rw [dist_comm,dist_eq_norm]
  exact err.trans small

/-- Bounded complete solutions with the same initial value agree for
    every positive time by convergence of the same mesh approximations. -/
theorem future_unique {w : ℝ → Pt} {M' L' D' : ℝ}
    (c : Bounds (field m b r) z M L D) (d : Bounds (field m b r) w M' L' D')
    (dz : ∀ t, HasDerivAt z (field m b r (z t)) t)
    (dw : ∀ t, HasDerivAt w (field m b r (w t)) t)
    (e : z 0 = w 0) {T : ℝ} (ht : 0 < T) : z T = w T := by
  have a := c.convergence dz ht
  rw [e] at a
  exact tendsto_nhds_unique a (d.convergence dw ht)

theorem orbit_bounds (a : Range m b r) {K : Set Pt} (hk : IsCompact K)
    (hz : ∀ v, decode m b r (z v) ∈ state b '' K) :
    ∃ M L D, Bounds (field m b r) z M L D := by
  obtain ⟨c,hc⟩ := hk.bddAbove_image (chart_cont m b r).norm.continuousOn
  let R := max c 0 + 1
  have large : 1 ≤ R := by unfold R; linarith [le_max_right c 0]
  have bounded (t : ℝ) : ‖z t‖ + 1 ≤ R := by
    obtain ⟨u,hu,eq⟩ := hz t
    have rev : chart m b r u = z t := by
      cases m with
      | up => exact eq
      | low =>
        funext i
        simp [chart,eq,decode,mul_div_cancel_left₀ _ (a.scale rfl).1.ne']
    have lim : ‖chart m b r u‖ ≤ c := hc ⟨u,hu,rfl⟩
    rw [rev] at lim
    exact add_le_add_left (lim.trans (le_max_left c 0)) 1
  exact ⟨R,bound_data a large bounded⟩

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- All finite positive horizons on one orbit, for one choice of parameters.
    No uniform efficiency claim is made for the resulting mesh. -/
theorem arbitrary_horizon {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    let K := omega4 (fun v => normX b (x v))
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧ Range m b r ∧
      ∃ z : ℝ → Pt, z 0 = input m b r s t ∧
        (∀ v, HasDerivAt z (field m b r (z v)) v) ∧
        (∀ v, decode m b r (z v) ∈ state b '' K) ∧
        (m = .low → ∀ v, -1 ≤ z v 1) ∧
        (∀ T : ℝ, 0 < T →
          Tendsto (approximation (field m b r) (input m b r s t) T) atTop (𝓝 (z T))) := by
  obtain ⟨m,a,k,r,s,t,mem,ran,z,init,dz,hz,minimal⟩ := complete_entry hb hu hs h0 nt
  obtain ⟨_,_,_,c⟩ := orbit_bounds ran (wide_arc ran.pos hu hs h0).omega_compact hz
  refine ⟨m,a,k,r,s,t,mem,ran,z,init,dz,hz,minimal,fun T ht => ?_⟩
  rw [← init]
  exact c.convergence dz ht

end
end AGlob.Entry
#print axioms AGlob.Entry.Bounds.global_error
#print axioms AGlob.Entry.future_unique
#print axioms AGlob.Entry.arbitrary_horizon
