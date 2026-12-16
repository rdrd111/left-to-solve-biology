import Stability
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

theorem restore_orbit (bp : 0 < b) (hu : b < 1) {g : ℝ → Pt} (a : orbit b g) (t : ℝ) :
    HasDerivAt (fun v => restore (g v))
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (restore (g t))) t := by
  rw [restore_field bp hu]
  apply hasDerivAt_pi.mpr
  intro i
  exact (hasDerivAt_pi.mp (a t) i).const_mul (factor i)

theorem Central.original_stable {W : Window} {P : Section → Section}
    {d : Section → Section → ℝ} (a : Central b W P d)
    (hb : 0.87899 ≤ b) (hu : b < 1) {p : Section} (hp : p ∈ W.core) (eq : P p = p)
    {g : ℝ → State} {T : ℝ} (ht : 0 < T) (period : ∀ t, g (t+T) = g t)
    (dg : ∀ t, HasDerivAt g
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g t)) t)
    (init : state b (normX b (g 0)) = embedPeak b p) : StableAt (nw b) g T := by
  have bp : 0 < b := by linarith
  have motion : orbit b (fun t => encode (g t)) := by
    simp only [encode_eq bp hu]
    exact original_to_state bp hu dg
  intro ε he
  obtain ⟨ρ,pr,track⟩ := a.stable hb hu motion hp eq ((encode_eq bp hu _).trans init)
    ht (congrArg encode ((congrArg g (zero_add T).symm).trans (period 0))) he
  obtain ⟨δ,pδ,start⟩ := Metric.continuousAt_iff.mp
    (encode_cont.continuousAt (x:=g 0)) ρ pr
  refine ⟨δ,pδ,?_⟩
  intro x sol near t h
  obtain ⟨s,e⟩ := track _ (encode_forward bp hu sol) (start near) t h
  obtain ⟨v,hv,es⟩ := (show g s ∈ g '' Icc 0 T by
    rw [← period_image ht period]; exact ⟨s,rfl⟩)
  refine ⟨v,hv,?_⟩
  rw [es]
  have k := (restore_dist _ _).trans_lt e
  simpa only [restore_encode] using k

end
end AGlob.Entry
#print axioms AGlob.Entry.Central.original_stable
