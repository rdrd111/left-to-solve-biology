import GridBlock
import Samples

/-! Lift the 13 recorded products to the original Grid functions. Also verify
    that run returns the upstream block on each raw witness without fallback. -/
namespace AASDiag.Sparse.GridBridge
open AGlob.Basin.Peak AASDiag.Sparse.Samples
open AGlob.Basin.Peak.Exclusion.FinalCheck.Checks (Block)
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Matches (p q w out : List ℤ) (k l : ℕ) : Prop :=
  shift (terms p) = k ∧ shift (terms q) = l ∧
  Grid.fits (terms p) k ∧ Grid.fits (terms q) l ∧
  terms out = Grid.conv Grid.degree Grid.join (terms p) (terms q)
    (shift (terms p)) (shift (terms q)) ∧
  ∀ x y : Block, x.out.a = terms p → y.out.a = terms q →
    run x y w = some (x.times y)

theorem lift_sample {p q w out : List ℤ} {k l : ℕ}
    (hp : shiftTest p k = true) (hq : shiftTest q l = true)
    (hc : certify p q k l w = true)
    (test : ∀ i : ℕ, i < 70 → out[i]? = some (reference p q k l i)) :
    Matches p q w out k l := by
  obtain ⟨hl, e, hf⟩ := shiftTest_ok hp
  obtain ⟨hr, f, hg⟩ := shiftTest_ok hq
  refine ⟨e, f, hf, hg, ?_, ?_⟩
  · rw [e, f]
    exact of_reference hl hr test
  · intro x y hx hy
    have ok : accepts x.out.a y.out.a (shift x.out.a) (shift y.out.a) w = true := by
      rw [hx,hy,e,f,accepts,write_terms hl,write_terms hr]
      exact hc
    simp only [run, if_pos ok, accepts_eq ok]
    rfl

theorem grid1 : Matches p1 q1 w1 out1 18 18 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample1
#print axioms grid1

theorem grid2 : Matches p2 q2 w2 out2 7 15 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample2
#print axioms grid2

theorem grid3 : Matches p3 q3 w3 out3 7 15 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample3
#print axioms grid3

theorem grid4 : Matches p4 q4 w4 out4 7 15 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample4
#print axioms grid4

theorem grid5 : Matches p5 q5 w5 out5 7 15 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample5
#print axioms grid5

theorem grid4000 : Matches p4000 q4000 w4000 out4000 0 18 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample4000
#print axioms grid4000

theorem grid8000 : Matches p8000 q8000 w8000 out8000 18 8 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample8000
#print axioms grid8000

theorem grid12000 : Matches p12000 q12000 w12000 out12000 18 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample12000
#print axioms grid12000

theorem grid16000 : Matches p16000 q16000 w16000 out16000 17 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample16000
#print axioms grid16000

theorem grid20000 : Matches p20000 q20000 w20000 out20000 18 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample20000
#print axioms grid20000

theorem grid24000 : Matches p24000 q24000 w24000 out24000 7 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample24000
#print axioms grid24000

theorem grid28000 : Matches p28000 q28000 w28000 out28000 0 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample28000
#print axioms grid28000

theorem grid32000 : Matches p32000 q32000 w32000 out32000 0 0 :=
  lift_sample (by decide +kernel) (by decide +kernel) (by decide +kernel) sample32000
#print axioms grid32000

end
end AASDiag.Sparse.GridBridge
