import Sparse

/- Converse of verify_sound for polynomials satisfying the size test. -/
namespace AASDiag.Sparse

theorem unused (j : Nat) (empty : ¬ ∃ u : Exp, u.idx = j) (p : Poly) :
    digit j p = 0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [digit,if_neg (show x.e.idx ≠ j from fun e => empty ⟨_,e⟩),ih,Int.zero_add]

theorem divisible (B : Int) (p q : Poly) (n i : Nat)
    (same : ∀ j, i ≤ j → j < i+n → digit j p = digit j q) :
    B^n ∣ suffix B i p - suffix B i q := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have d := same i (Nat.le_refl _) (by omega)
    rw [Int.pow_succ,Int.mul_comm,peel B i p,peel B i q,d,
        Int.add_sub_add_left,←Int.mul_sub]
    exact Int.mul_dvd_mul_left B (ih (i+1) (fun j lo hi => same j (by omega) (by omega)))

/-- Under the explicit norm test the residue test is also necessary.
    No injectivity of the encoding on the discarded degrees is required. -/
theorem verify_iff (p q w : Poly) :
    verify p q w = true ↔
      norm p * norm q + norm w < 2^125 ∧
      ∀ u : Exp, u.deg ≤ 4 → coeff u (times p q) = coeff u w := by
  constructor
  · intro h
    refine ⟨?_,verify_sound p q w h⟩
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  · rintro ⟨sm,h⟩
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨sm,?_⟩
    rw [pack_eq,pack_eq,pack_eq,←suffix_times,unitAt_eq]
    apply Int.emod_eq_zero_of_dvd
    apply divisible
    intro j _ hj
    by_cases occ : ∃ u : Exp, u.idx = j
    · obtain ⟨u,rfl⟩ := occ
      have low := (below u).mp hj
      rw [digit_eq low,digit_eq low,h u low]
    · rw [unused j occ,unused j occ]

#print axioms verify_iff
end AASDiag.Sparse
