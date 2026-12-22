import Carry

namespace AASDiag.Carry

def lastCols : List Row → List V → List V
  | [], vs => vs
  | r :: rs, vs => lastCols rs (advance r vs)

def segment (rs : List Row) (vs out : List V) : Bool :=
  check rs vs && decide (lastCols rs vs = out)

theorem check_append (xs ys : List Row) (vs : List V) :
    check (xs ++ ys) vs = (check xs vs && check ys (lastCols xs vs)) := by
  induction xs generalizing vs with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append,check,lastCols,ih,Bool.and_assoc]

theorem join {xs ys : List Row} {vs mid : List V}
    (a : segment xs vs mid = true) (b : check ys mid = true) :
    check (xs ++ ys) vs = true := by
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at a
  rw [check_append,a.1,a.2,b]
  rfl

#print axioms join
end AASDiag.Carry
