import Bridge

/- Signed input trimming and output rescaling. Input trimming is toward
   zero. The final division is Euclidean, including for negative sums. -/
namespace AASDiag.Sparse

def slice (k : Nat) (x : Int) : Int :=
  let v : Int := (x.natAbs : Int) / (2:Int)^k
  if x < 0 then -v else v

def rescale (s : Nat) (w : List Int) : List Int :=
  w.map (fun x => x / (2:Int)^s)

theorem scaled_bin (p q w : List Int) (s : Nat) (ok : verify70 p q w = true)
    (i : Nat) (hi : i < 70) :
    (rescale s w)[i]? = some (bin i (ofList p) (ofList q) / (2:Int)^s) := by
  rw [rescale, List.getElem?_map, verify70_sound p q w ok i hi]
  rfl

/-- Both pre-shifts are in the range of the original packed computation. -/
def certify (p q : List Int) (k l : Nat) (w : List Int) : Bool :=
  decide (k ≤ 39 ∧ l ≤ 39) && verify70 (p.map (slice k)) (q.map (slice l)) w

def reference (p q : List Int) (k l i : Nat) : Int :=
  bin i (ofList (p.map (slice k))) (ofList (q.map (slice l))) / (2:Int)^(80-k-l)

theorem certify_sound (p q : List Int) (k l : Nat) (w : List Int)
    (ok : certify p q k l w = true) :
    2 ≤ 80-k-l ∧ p.length = 70 ∧ q.length = 70 ∧ w.length = 70 ∧
    ∀ i : Nat, i < 70 → (rescale (80-k-l) w)[i]? = some (reference p q k l i) := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have t := ok.2
  simp only [verify70,Bool.and_eq_true,decide_eq_true_eq,List.length_map] at t
  exact ⟨by omega,t.1.1,t.1.2.1,t.1.2.2,fun i hi => scaled_bin _ _ _ _ ok.2 i hi⟩

/-- Two passing raw outputs must agree, including outside the leading entries. -/
theorem unique_output (p q w v : List Int)
    (a : verify70 p q w = true) (b : verify70 p q v = true) : w = v := by
  have c := a
  have d := b
  simp only [verify70,Bool.and_eq_true,decide_eq_true_eq] at c d
  apply List.ext_getElem?
  intro i
  by_cases h : i < 70
  · rw [verify70_sound p q w a i h,verify70_sound p q v b i h]
  · rw [List.getElem?_eq_none (show w.length ≤ i by omega),
        List.getElem?_eq_none (show v.length ≤ i by omega)]

#print axioms scaled_bin
#print axioms certify_sound
#print axioms unique_output
end AASDiag.Sparse
