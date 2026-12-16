import Returns
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- All conclusions here are independent of any entry or return test. -/
theorem below_threshold :
    ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
      0.000819194611143281390411 < N₀ ∧ N₀ < 0.000819194611143281390412 ∧
      (∀ M, IsHopfThreshold M → M = N₀) ∧
      (∀ N : ℝ, 0 < N → N < N₀ →
        ∃ P, IsPosEquilibrium N P ∧ OffAxis P ∧
          (∀ Q, IsPosEquilibrium N Q → Q = P) ∧
          ∀ u, InNonnegOrthant u → ∃ x : ℝ → State, x 0 = u ∧ IsSolution N x ∧
            (∀ t : ℝ, 0 ≤ t → load4 (encode (x t)) ≤ max 2 (load4 (encode u))) ∧
            ∀ y, y 0 = u → IsSolution N y → EqOn y x (Ici 0)) := by
  obtain ⟨N₀,k,lo,hi⟩ := cutoff
  refine ⟨N₀,k,lo,hi,fun _ e => threshold_unique e k,?_⟩
  intro N hn hN
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hN.trans k.2.1)
  exact ⟨eq4 b,eq_pos hb hu,equilibrium_off_axis k hn hN (eq_pos hb hu),
    fun _ e => eq_unique hb hu e,fun _ pos => initial_value hn (hN.trans k.2.1) pos⟩

/-- What remains to certify on the wider parameter range. -/
structure WideChecks : Prop where
  central : ∀ a ∈ bands, ∃ n : ℕ, ∃ R : Fin n → TimeBox, BoxChecks a R
  progress : ∀ a ∈ bands, ∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ProgressChecks b a.window
  entrance : ∀ b ∈ Ico (0.87899:ℝ) 1, EntranceChecks b

theorem WideChecks.returns (checks : WideChecks)
    {b : ℝ} (hb : b ∈ Ico (0.87899:ℝ) 1) : CycleConclusion (nw b) (eq4 b) := by
  obtain ⟨a,ha,hm⟩ := select_band hb.1 hb.2
  obtain ⟨n,R,ready⟩ := checks.central a ha
  obtain ⟨P,core⟩ := (ready.sound ha).assemble ha hb hm
  exact from_returns hb.1 hb.2 core ((checks.progress a ha b hb hm).sound ha hb.1 hb.2)
    (checks.entrance b hb).sound

/-- In the original parameter, the certified coverage of the parameter
    grid extends beyond 0.0008164. The dynamical claim still requires
    proofs of the three fields of WideChecks. -/
theorem WideChecks.wide (checks : WideChecks) {N : ℝ} (hn : 0 < N) (hi : N ≤ nw 0.87899) :
    ∃ P, IsPosEquilibrium N P ∧ (∀ Q, IsPosEquilibrium N Q → Q = P) ∧
      OffAxis P ∧ CycleConclusion N P := by
  obtain ⟨b,hb,rfl⟩ := wide_parameters hn hi
  obtain ⟨N₀,k,l,_⟩ := cutoff
  have sm : nw b < N₀ := by linarith only [hi,l,overlap.2]
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  exact ⟨eq4 b,eq_pos bp hb.2,fun _ e => eq_unique bp hb.2 e,
    equilibrium_off_axis k hn sm (eq_pos bp hb.2),checks.returns hb⟩

/-- Kept separate from the wide computations. This is the interval
    requiring a distinct near-threshold proof. -/
def NearRange (N₀ : ℝ) : Prop :=
  ∀ N : ℝ, 0.0008164 ≤ N → N < N₀ → ∀ P, IsPosEquilibrium N P → CycleConclusion N P

/-- Conditional assembly in the original coordinates and parameter.
    No assertion about Floquet multipliers of the cycle is included. -/
theorem combine_ranges (checks : WideChecks) {N₀ : ℝ} (k : IsHopfThreshold N₀)
    (near : NearRange N₀) {N : ℝ} (hn : 0 < N) (hi : N < N₀) :
    ∃ P, IsPosEquilibrium N P ∧ (∀ Q, IsPosEquilibrium N Q → Q = P) ∧
      OffAxis P ∧ CycleConclusion N P := by
  rcases le_or_gt N (nw 0.87899) with low|high
  · exact checks.wide hn low
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hi.trans k.2.1)
  exact ⟨eq4 b,eq_pos hb hu,fun _ e => eq_unique hb hu e,
    equilibrium_off_axis k hn hi (eq_pos hb hu),
    near _ (by linarith only [high,overlap.1]) hi _ (eq_pos hb hu)⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.below_threshold
#print axioms AGlob.Entry.WideChecks.wide
#print axioms AGlob.Entry.combine_ranges
