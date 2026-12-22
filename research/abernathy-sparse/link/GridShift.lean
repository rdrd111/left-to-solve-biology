import GridExact

/-! Characterize the range of the automatic shifts used in AASProgram. -/
namespace AASDiag.Sparse.GridBridge
open AGlob.Basin.Peak
noncomputable section

def shift (a : Grid.Terms) := (Grid.mass a).toNat.log2 - 61

theorem shift_minimal (a : Grid.Terms) (k : ℕ) :
    Grid.mass a / 2^k < 2^62 ↔ shift a ≤ k := by
  rw [Int.ediv_lt_iff_lt_mul (by positivity : 0 < (2:ℤ)^k),← pow_add]
  have mass := Grid.mass_pos a
  rw [show (2:ℤ)^(62+k) = ((2^(62+k) : ℕ) : ℤ) by simp,← Int.toNat_lt mass]
  unfold shift
  by_cases z : (Grid.mass a).toNat = 0
  · rw [z,Nat.log2_zero]
    exact iff_of_true (by positivity) (by omega)
  rw [← Nat.log2_lt z]
  omega

theorem shift_fits (a : Grid.Terms) :
    Grid.fits a (shift a) ↔ Grid.mass a < 2^101 := by
  have t := shift_minimal a 39
  rw [Int.ediv_lt_iff_lt_mul (by decide : 0 < (2:ℤ)^39),← pow_add] at t
  rw [Grid.fits,shift_minimal,and_iff_left le_rfl]
  exact t.symm

theorem exact_auto {a b : Grid.Terms} (ha : Grid.mass a < 2^101)
    (hb : Grid.mass b < 2^101) (w : List ℤ) :
    accepts a b (shift a) (shift b) w = true ↔ w = raw a b (shift a) (shift b) :=
  exact_witness ((shift_fits _).mpr ha) ((shift_fits _).mpr hb) w

def listMass (v : List ℤ) := (v.map Int.natAbs).sum

theorem mass_terms {v : List ℤ} (h : v.length = 70) :
    Grid.mass (terms v) = (listMass v : ℤ) := by
  unfold listMass
  conv => rhs; rw [← write_terms h]
  rw [Nat.cast_list_sum,List.map_ofFn,List.map_ofFn,Fin.sum_ofFn,Grid.mass]
  simp only [Function.comp_apply,Int.natCast_natAbs]

def shiftTest (v : List ℤ) (k : ℕ) : Bool :=
  decide (v.length = 70 ∧ listMass v < 2^101 ∧ (listMass v).log2 - 61 = k)

theorem shiftTest_ok {v : List ℤ} {k : ℕ} (h : shiftTest v k = true) :
    v.length = 70 ∧ shift (terms v) = k ∧ Grid.fits (terms v) k := by
  obtain ⟨hl, hm, hk⟩ := of_decide_eq_true h
  have e : shift (terms v) = k := by
    rw [shift, mass_terms hl, Int.toNat_natCast]
    exact hk
  refine ⟨hl, e, ?_⟩
  rw [← e, shift_fits, mass_terms hl]
  exact_mod_cast hm

#print axioms shift_minimal
#print axioms shift_fits
#print axioms exact_auto
#print axioms shiftTest_ok
end
end AASDiag.Sparse.GridBridge
