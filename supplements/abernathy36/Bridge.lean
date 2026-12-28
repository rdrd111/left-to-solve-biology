
namespace AAS.Threshold
open Bio.oncolytic_virotherapy_abernathy_conjecture Filter Topology

/-- Two least positive Hopf roots coincide, regardless of parameterization. -/
theorem eq_N0_of_hopf {M : ℝ} (hm : IsHopfThreshold M) : M = N0 := by
  have hn := isHopfThreshold_N0
  rcases lt_trichotomy M N0 with h | h | h
  · obtain ⟨P, hp, hz⟩ := hm.2.2.1
    exact (hn.2.2.2 M hm.1 h P hp hz).elim
  · exact h
  · obtain ⟨P, hp, hz⟩ := hn.2.2.1
    exact (hm.2.2.2 N0 hn.1 h P hp hz).elim

/-- Transfer the independent proof in #1443 to the specific N0 chosen by #570. -/
theorem closed_at_threshold (N : ℝ) (h : N0 ≤ N) (hu : N < δ_V) :
    ∃ P : State, IsPosEquilibrium N P ∧
      (∀ Q : State, IsPosEquilibrium N Q → Q = P) ∧
      ∀ x : ℝ → State, IsSolution N x → 0 < U (x 0) → Tendsto x atTop (𝓝 P) := by
  obtain ⟨M, hm, _, _, hc⟩ := AGlob.convergence_including_boundary
  rw [eq_N0_of_hopf hm] at hc
  exact hc N h hu

end AAS.Threshold
