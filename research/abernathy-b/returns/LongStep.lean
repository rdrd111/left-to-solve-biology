import CompleteArc
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Constants for a bounded exact solution. Only the exact orbit needs
    an a priori bound. Numerical points will be controlled by induction. -/
structure Bounds (F : Pt → Pt) (z : ℝ → Pt) (M L D : ℝ) : Prop where
  size : 1 ≤ M
  lip_pos : 1 ≤ L
  coeff_pos : 1 ≤ D
  orbit : ∀ t, ‖z t‖ + 1 ≤ M
  lip : ∀ x y, ‖x‖ ≤ M+1 → ‖y‖ ≤ M+1 → ‖F x - F y‖ ≤ L*‖x-y‖
  coeff : ∀ x, ‖x‖ ≤ M → ‖F x‖ ≤ D ∧ ‖linearTerm F x (F x)‖ ≤ D ∧
    ‖quadTerm F x (F x)‖ ≤ D

theorem field_cont (m : Mode) (b r : ℝ) : Continuous (field m b r) := by
  apply continuous_pi
  intro i
  cases m <;> fin_cases i <;> simp [field,scaled,rhs,kon] <;> fun_prop

theorem bound_data {m : Mode} {b r : ℝ} (a : Range m b r) {z : ℝ → Pt}
    {M : ℝ} (hm : 1 ≤ M) (hz : ∀ t, ‖z t‖ + 1 ≤ M) :
    ∃ L D, Bounds (field m b r) z M L D := by
  let F := field m b r
  let K := M+3
  have dk (x : Pt) (hx : ‖x‖ ≤ M+1) : ‖decode m b r x‖ ≤ K := by
    cases m with
    | up => exact hx.trans (by unfold K; linarith)
    | low =>
      have norm : ‖center b‖ ≤ 2 := by
        obtain ⟨p,q,v,_⟩ := param_bounds a.lower a.upper
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
        intro i
        fin_cases i <;> simp [center,Real.norm_eq_abs,abs_le] <;>
          constructor <;> linarith [p.1,p.2,q.1,q.2,v.1,v.2]
      change ‖center b + amp b r • x‖ ≤ K
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (a.scale rfl).1]
      unfold K
      linarith [mul_le_of_le_one_left (norm_nonneg x) (a.scale rfl).2]
  let g := fun x => ‖F x‖ + ‖linearTerm F x (F x)‖ + ‖quadTerm F x (F x)‖
  have fc : Continuous F := field_cont m b r
  have gc : Continuous g := by unfold g linearTerm quadTerm; fun_prop
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:Pt) M).bddAbove_image gc.continuousOn
  refine ⟨30*K+4,max c 1,hm,by unfold K; linarith,le_max_right _ _,hz,
    fun x y hx hy => chart_lip a.pos (fun h => (a.scale h).1)
      (by unfold K; linarith) (dk x hx) (dk y hy),?_⟩
  intro x hx
  have u : g x ≤ max c 1 :=
    (hc ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩).trans (le_max_left _ _)
  unfold g at u
  change ‖F x‖ ≤ _ ∧ ‖linearTerm F x (F x)‖ ≤ _ ∧ ‖quadTerm F x (F x)‖ ≤ _
  have v := norm_nonneg (F x)
  have l := norm_nonneg (linearTerm F x (F x))
  have q := norm_nonneg (quadTerm F x (F x))
  exact ⟨by linarith,by linarith,by linarith⟩

def defect (L D : ℝ) := (L+1)*D

theorem Bounds.local_jet {m : Mode} {b r M L D t : ℝ} {z : ℝ → Pt}
    (c : Bounds (field m b r) z M L D) {x : Pt} (hx : ‖x‖ ≤ M)
    (ht : 0 ≤ t) (small : 2*D*t ≤ 1) :
    let F := field m b r
    ‖jet F x t‖ ≤ M+1 ∧
    ‖F (jet F x t) - (F x + t • linearTerm F x (F x))‖ ≤ defect L D*t^2 := by
  intro F
  let v := F x
  let l := linearTerm F x v
  let q := quadTerm F x v
  let u := x+t • v
  have dp : 0 ≤ D := by linarith [c.coeff_pos]
  have lp : 0 ≤ L := by linarith [c.lip_pos]
  obtain ⟨hv,hl,hq⟩ : ‖v‖ ≤ D ∧ ‖l‖ ≤ D ∧ ‖q‖ ≤ D := c.coeff x hx
  have tu : t ≤ 1 := by linarith [mul_le_mul_of_nonneg_right c.coeff_pos ht]
  have un : ‖u‖ ≤ M+1/2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    linarith only [hx,small,mul_le_mul_of_nonneg_left hv ht]
  have delta : ‖jet F x t-u‖ ≤ D*t^2 := by
    change ‖u + (t^2/2) • l-u‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t),mul_nonneg dp (sq_nonneg t)]
  have jn : ‖jet F x t‖ ≤ M+1 :=
    (norm_le_norm_sub_add _ u).trans (by
      linarith only [un,delta,small,mul_le_mul_of_nonneg_left tu (mul_nonneg dp ht)])
  refine ⟨jn,?_⟩
  have dv : ‖F (jet F x t)-F u‖ ≤ L*(D*t^2) :=
    (c.lip _ _ jn (by linarith only [un])).trans (mul_le_mul_of_nonneg_left delta lp)
  have e : F u - F x = t • l + t^2 • q := field_expansion m b r x v t
  have qe : F u - (F x + t • l) = t^2 • q := by
    rw [← sub_sub,e,add_sub_cancel_left]
  change ‖F (jet F x t) - (F x + t • l)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F u) _).trans
  rw [qe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  unfold defect
  linarith only [dv,mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

theorem Bounds.one_step {m : Mode} {b r M L D v h R : ℝ} {z : ℝ → Pt}
    (c : Bounds (field m b r) z M L D)
    (dz : ∀ t, HasDerivAt z (field m b r (z t)) t)
    {x : Pt} (hx : ‖x‖ ≤ M) (hp : 0 ≤ h) (small : 2*D*h ≤ 1) (hr : 0 ≤ R)
    (budget : ‖z v-x‖ + defect L D*h^3 < (1-L*h)*R) :
    ‖z (v+h)-jet (field m b r) x h‖ < R := by
  let F := field m b r
  let e := fun t => z (v+t)-jet F x t
  let de := fun t => F (z (v+t))-(F x+t • linearTerm F x (F x))
  have lp : 0 ≤ L := by linarith [c.lip_pos]
  have dp : 0 ≤ D := by linarith [c.coeff_pos]
  have d0 : 0 ≤ defect L D := by unfold defect; positivity
  have der (t : ℝ) (_ : t ∈ Icc 0 h) : HasDerivAt e (de t) t :=
    ((dz _).comp_const_add v t).sub (jet_deriv F x t)
  have bd (t : ℝ) (ht : t ∈ Icc 0 h) (he : ‖e t‖ < R) :
      ‖de t‖ ≤ L*R+defect L D*h^2 := by
    obtain ⟨jn,err⟩ := c.local_jet hx ht.1
      ((mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*D)).trans small)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F (jet F x t)) _).trans
    apply add_le_add
    · exact (c.lip _ _ (by linarith only [c.orbit (v+t)]) jn).trans
        (mul_le_mul_of_nonneg_left he.le lp)
    · exact err.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) d0)
  have start : ‖e 0‖ + (L*R+defect L D*h^2)*h < R := by
    rw [show e 0 = z v-x by simp [e,jet]]
    linarith only [budget]
  exact (tube der bd (by positivity) start h (right_mem_Icc.mpr hp)).trans_lt start

/-- Uniform error envelope for a mesh with step h up to time T. -/
def envelope (L D h T : ℝ) := defect L D*h^2*Real.exp ((2*L+2)*T)

theorem envelope_step {L D h T : ℝ} (lp : 0 ≤ L) (dp : 0 ≤ D)
    (hp : 0 ≤ h) (small : (2*L+2)*h ≤ 1) (tp : 0 ≤ T) :
    envelope L D h T + defect L D*h^3 ≤ (1-L*h)*envelope L D h (T+h) := by
  have ce : 0 ≤ defect L D := by unfold defect; positivity
  have en : 0 ≤ envelope L D h T := by unfold envelope; positivity
  have ge : defect L D*h^2 ≤ envelope L D h T :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have f : 0 ≤ 1-L*h := by linarith only [small,hp]
  have lb : 1+h ≤ (1-L*h)*Real.exp ((2*L+2)*h) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) f)
    linarith only [mul_le_mul_of_nonneg_left small (mul_nonneg lp hp),hp]
  have e : envelope L D h (T+h) = envelope L D h T*Real.exp ((2*L+2)*h) := by
    unfold envelope
    rw [mul_add (2*L+2),Real.exp_add,mul_assoc (defect L D*h^2)]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left lb en,mul_le_mul_of_nonneg_left ge hp]
end
end AGlob.Entry
#print axioms AGlob.Entry.Bounds.one_step
#print axioms AGlob.Entry.envelope_step
