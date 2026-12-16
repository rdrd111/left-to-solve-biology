import Omega
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def approximation (F : Pt → Pt) (u : Pt) (T : ℝ) (n : ℕ) :=
  march F u (T/(n+1:ℝ)) (n+1)

/-- The map defined by mesh refinement is independent of the chosen
    subsequence of late visits to the entrance. -/
theorem refine_limit {F : Pt → Pt} {u z : Pt} {T : ℝ} (ht : 0 < T)
    (bound : ∀ (n : ℕ) (h : ℝ), 0 < h → n*h = T → dist z (march F u h n) ≤ 21500*h^2) :
    Tendsto (approximation F u T) atTop (𝓝 z) := by
  have sm : Tendsto (fun n : ℕ => T/(n+1:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul T
  have up : Tendsto (fun n : ℕ => 21500*(T/(n+1:ℝ))^2) atTop (𝓝 0) := by
    simpa using (sm.pow 2).const_mul 21500
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [up.eventually (gt_mem_nhds hp)] with n hn
  rw [dist_comm]
  exact (bound (n+1) _ (div_pos ht (by positivity))
    (by rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)])).trans_lt hn

theorem error256 {F : Pt → Pt} {u z : Pt} {T : ℝ} (ht : T ∈ Ioc (0:ℝ) (1/1024))
    (bound : ∀ (n : ℕ) (h : ℝ), 0 < h → n*h = T → dist z (march F u h n) ≤ 21500*h^2) :
    dist z (march F u (T/256) 256) < 1/3000000 := by
  have h := div_pos ht.1 (by norm_num : (0:ℝ) < 256)
  apply (bound 256 _ h (by norm_num; ring)).trans_lt
  have w := pow_le_pow_left₀ h.le (div_le_div_of_nonneg_right ht.2 (by norm_num)) 2
  linarith only [w]

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem refined_entry {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧ (m = .low → 0 < amp b r) ∧
      let F := field m b r
      let u := input m b r s t
      let y := fun v => chart m b r (normX b (x v))
      ∀ T ∈ Ioc (0:ℝ) (1/1024), ∃ z ∈ omega4 y,
        MapClusterPt z (entryFilter y u) (fun v => y (v+T)) ∧
        Tendsto (approximation F u T) atTop (𝓝 z) ∧
        dist z (march F u (T/256) 256) < 1/3000000 := by
  obtain ⟨m,a,k,r,s,t,mem,pa,sol⟩ := omega_transport hb hu hs h0 nt
  refine ⟨m,a,k,r,s,t,mem,pa,?_⟩
  intro F u y T ht
  obtain ⟨z,hz,hc,w⟩ := sol T ht
  exact ⟨z,hz,hc,refine_limit ht.1 w,error256 ht w⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.refined_entry
