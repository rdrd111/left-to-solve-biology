import GridShift
import ProgramSlice

/-! Block-level application using just the declarations extracted from AASProgram.
    In a complete build replace the second import with 'import AASProgram'. -/
namespace AASDiag.Sparse.GridBridge
open AGlob.Basin.Peak
open AGlob.Basin.Peak.Exclusion.FinalCheck
open AGlob.Basin.Peak.Exclusion.FinalCheck.Checks (Block)
noncomputable section

theorem packable_iff (a : Grid.Terms) :
    Checks.packable a = true ↔ Grid.mass a < 2^101 := by
  rw [Checks.packable,decide_eq_true_eq]
  exact shift_fits a

/-- All the terms in the upstream radius, without evaluating the dense product. -/
def radius (p q : Grid.Model) (k l : ℕ) : ℤ :=
  70 + Grid.up p.r (Grid.mass q.a + q.r) + Grid.up (Grid.mass p.a) q.r +
    Grid.up (Grid.lost p.a k) (Grid.mass q.a) +
    Grid.up (Grid.mass p.a) (Grid.lost q.a l) + Grid.highCost Grid.degree p.a q.a

theorem radius_eq (p q : Grid.Model) (k l : ℕ) :
    radius p q k l = (Grid.mul p q k l).r := rfl

/-- Fail closed on a malformed witness. A correct witness reconstructs the
    full output block, including upstream flags even if an input was invalid. -/
def run (x y : Block) (w : List ℤ) : Option Block :=
  let a := x.out.a
  let b := y.out.a
  let k := shift a
  let l := shift b
  if accepts a b k l w then
    some ⟨⟨terms (rescale (80-k-l) w), radius x.out y.out k l⟩,
      x.ok && y.ok && Checks.packable a && Checks.packable b⟩
  else none

theorem run_sound {x y z : Block} {w : List ℤ} (h : run x y w = some z) :
    z = x.times y := by
  simp only [run] at h
  split at h
  · rename_i ok
    rw [← Option.some.inj h,accepts_eq ok]
    rfl
  · contradiction

theorem run_exact {x y : Block} (hx : Checks.packable x.out.a = true)
    (hy : Checks.packable y.out.a = true) (w : List ℤ) :
    run x y w = some (x.times y) ↔
      w = raw x.out.a y.out.a (shift x.out.a) (shift y.out.a) := by
  rw [← exact_auto ((packable_iff _).mp hx) ((packable_iff _).mp hy)]
  simp only [run]
  split
  · rename_i ok
    rw [accepts_eq ok]
    exact iff_of_true rfl ok
  · rename_i no
    exact iff_of_false (by simp) no

/-- The wrapper can replace times in any context, even with an untrusted
    witness generator. If the certificate fails it falls back to times. -/
def fallback (w : List ℤ) (x y : Block) : Block :=
  match run x y w with
  | some z => z
  | none => x.times y

theorem fallback_eq (gen : Block → Block → List ℤ) :
    (fun x y => fallback (gen x y) x y) = Checks.Block.times := by
  funext x y
  unfold fallback
  split
  · exact run_sound (by assumption)
  · rfl

#print axioms packable_iff
#print axioms radius_eq
#print axioms run_sound
#print axioms run_exact
#print axioms fallback_eq
end
end AASDiag.Sparse.GridBridge
