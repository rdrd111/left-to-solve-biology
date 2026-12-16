import Jet
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Exact real arithmetic at the mesh nodes. -/
def march (F : Pt → Pt) (x : Pt) (h : ℝ) : ℕ → Pt
  | 0 => x
  | n+1 => jet F (march F x h n) h

def radius (h T : ℝ) := h^2*(1+22000000*T)

theorem radius_upper {T h : ℝ} (ht : T ≤ 1/1024) :
    radius h T ≤ 21500*h^2 := by
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg h),sq_nonneg h]

theorem radius_step {h T : ℝ} (hp : 0 ≤ h) (ht : T+h ≤ 1/1024) :
    radius h T + 18500000*h^3 ≤ (1-154*h)*radius h (T+h) := by
  have up := mul_le_mul_of_nonneg_left (radius_upper (h:=h) ht) hp
  unfold radius at *
  linarith only [up,pow_nonneg hp 3]

theorem Range.drift {m : Mode} {b r h : ℝ} (a : Range m b r)
    {x : Pt} (hx : ‖x‖ ≤ 2) (hh : h ∈ Icc (0:ℝ) (1/1024)) :
    ‖jet (field m b r) x h‖ ≤ ‖x‖+334*h := by
  let F := field m b r
  let l := linearTerm F x (F x)
  have hl : ‖l‖ ≤ 47740 := (a.coefficients hx).1
  have v : ‖F x‖ ≤ 310 := a.speed hx
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hh.1,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg h),
    mul_le_mul_of_nonneg_left v hh.1,mul_le_mul_of_nonneg_left hh.2 hh.1,hh.1]

theorem Range.mesh {m : Mode} {b r h : ℝ} (a : Range m b r)
    {x : Pt} (hx : ‖x‖ ≤ 1.4) (hp : 0 ≤ h) (n : ℕ) (ht : n*h ≤ 1/1024) :
    let F := field m b r
    ‖march F x h n‖ ≤ ‖x‖ + 334*(n*h) ∧
    Carries F (n*h) (Metric.ball x (h^2))
      (Metric.ball (march F x h n) (radius h (n*h))) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,march,le_refl,true_and]
    refine ⟨le_rfl,?_⟩
    intro y _ v _ mem
    simpa [radius] using mem
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have tn : 0 ≤ (n:ℝ)*h := by positivity
    have hh : h ∈ Icc (0:ℝ) (1/1024) := ⟨hp,by linarith only [ht,tn]⟩
    obtain ⟨dr,ca⟩ := ih (by linarith only [ht,hp])
    have xn : ‖march (field m b r) x h n‖ ≤ 2 := by linarith only [dr,hx,ht,hp]
    have hr : radius h (n*h+h) ∈ Icc (0:ℝ) (1/2) := by
      refine ⟨by unfold radius; positivity,(radius_upper ht).trans ?_⟩
      linarith only [pow_le_pow_left₀ hp hh.2 2]
    simp only [Nat.cast_succ,add_mul,one_mul,march]
    exact ⟨(a.drift xn hh).trans (by linarith only [dr]),
      ca.chain (a.advance xn hh hr (radius_step hp ht))⟩

theorem kept_mesh {m : Mode} {a : Tile} {b r s t h : ℝ} (n : ℕ)
    (hb : 0.87899 ≤ b) (hu : b < 1) (k : Kept m a) (mem : a.contains b r s t)
    (pa : m = .low → 0 < amp b r) (hp : 0 ≤ h) (ht : n*h ≤ 1/1024) :
    let F := field m b r
    let x := input m b r s t
    Carries F (n*h) (Metric.ball x (h^2))
      (Metric.ball (march F x h n) (21500*h^2)) := by
  obtain ⟨a,hx⟩ := kept_input hb hu k mem pa
  have c := (a.mesh hx hp n ht).2
  exact ⟨c.1,fun y dy v hv mem => Metric.ball_subset_ball
    (radius_upper ht) (c.2 y dy v hv mem)⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.Range.mesh
#print axioms AGlob.Entry.kept_mesh
