import Initial
import Mathlib.Analysis.Complex.Basic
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
#print axioms AGlob.equilibrium_off_axis
