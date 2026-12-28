
/- Supplement by rdrd111 with OpenAI Codex. Uses the exact parameterization
   and sign lemmas of ttabernacki's #570. No floating-point computations. -/
namespace AAS.Threshold
open Bio.oncolytic_virotherapy_abernathy_conjecture

private noncomputable def left36 : ℝ := 724010411441471630065791788025943451713 / 10^38
private noncomputable def right36 : ℝ := 724010411441471630065791788025943451714 / 10^38

theorem N0_bounds36 :
    (819194611143281390411442705111074 : ℝ) / 10^36 < N0 ∧
    N0 < 819194611143281390411442705111075 / 10^36 := by
  have hp : 0 < left36 := by norm_num [left36]
  have hl : left36 < sStar := by
    have d : 0 < Dpoly left36 := by norm_num [Dpoly, left36]
    rcases lt_trichotomy left36 sStar with h | h | h
    · exact h
    · rw [h, sStar_spec.2.2] at d
      exact (lt_irrefl _ d).elim
    · exact (not_lt_of_ge d.le (Dpoly_neg_of_root sStar_pos h sStar_spec.2.2)).elim
  have hr : sStar < right36 := by
    have d : Dpoly right36 < 0 := by norm_num [Dpoly, right36]
    rcases lt_trichotomy sStar right36 with h | h | h
    · exact h
    · rw [← h, sStar_spec.2.2] at d
      exact (lt_irrefl _ d).elim
    · have hpos : 0 < right36 := by norm_num [right36]
      exact (not_lt_of_ge d.le (Dpoly_pos_of_root hpos h sStar_spec.2.2)).elim
  refine ⟨lt_trans ?_ (Nof_strictAnti sStar_pos.le hr),
          lt_trans (Nof_strictAnti hp.le hl) ?_⟩
  · norm_num [Nof, Gs, Hs, g1, k, B, a, right36, δ_I, c, δ_E, α, δ_V]
  · norm_num [Nof, Gs, Hs, g1, k, B, a, left36, δ_I, c, δ_E, α, δ_V]

end AAS.Threshold
