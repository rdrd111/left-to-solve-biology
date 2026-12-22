import Sparse

/- Exponent order and rank formula from AASGrid in @0thomas note 18088. -/
namespace AASDiag.Sparse
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def basis : List Exp := [
  ⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩,
  ⟨2,0,0,0⟩, ⟨1,1,0,0⟩, ⟨1,0,1,0⟩, ⟨1,0,0,1⟩, ⟨0,2,0,0⟩,
  ⟨0,1,1,0⟩, ⟨0,1,0,1⟩, ⟨0,0,2,0⟩, ⟨0,0,1,1⟩, ⟨0,0,0,2⟩,
  ⟨3,0,0,0⟩, ⟨2,1,0,0⟩, ⟨2,0,1,0⟩, ⟨2,0,0,1⟩, ⟨1,2,0,0⟩,
  ⟨1,1,1,0⟩, ⟨1,1,0,1⟩, ⟨1,0,2,0⟩, ⟨1,0,1,1⟩, ⟨1,0,0,2⟩,
  ⟨0,3,0,0⟩, ⟨0,2,1,0⟩, ⟨0,2,0,1⟩, ⟨0,1,2,0⟩, ⟨0,1,1,1⟩,
  ⟨0,1,0,2⟩, ⟨0,0,3,0⟩, ⟨0,0,2,1⟩, ⟨0,0,1,2⟩, ⟨0,0,0,3⟩,
  ⟨4,0,0,0⟩, ⟨3,1,0,0⟩, ⟨3,0,1,0⟩, ⟨3,0,0,1⟩, ⟨2,2,0,0⟩,
  ⟨2,1,1,0⟩, ⟨2,1,0,1⟩, ⟨2,0,2,0⟩, ⟨2,0,1,1⟩, ⟨2,0,0,2⟩,
  ⟨1,3,0,0⟩, ⟨1,2,1,0⟩, ⟨1,2,0,1⟩, ⟨1,1,2,0⟩, ⟨1,1,1,1⟩,
  ⟨1,1,0,2⟩, ⟨1,0,3,0⟩, ⟨1,0,2,1⟩, ⟨1,0,1,2⟩, ⟨1,0,0,3⟩,
  ⟨0,4,0,0⟩, ⟨0,3,1,0⟩, ⟨0,3,0,1⟩, ⟨0,2,2,0⟩, ⟨0,2,1,1⟩,
  ⟨0,2,0,2⟩, ⟨0,1,3,0⟩, ⟨0,1,2,1⟩, ⟨0,1,1,2⟩, ⟨0,1,0,3⟩,
  ⟨0,0,4,0⟩, ⟨0,0,3,1⟩, ⟨0,0,2,2⟩, ⟨0,0,1,3⟩, ⟨0,0,0,4⟩]

def Exp.rank (e : Exp) : Nat :=
  let n := e.deg
  let m := e.b + e.c + e.d
  let l := e.c + e.d
  n*(n+1)*(n+2)*(n+3)/24 + m*(m+1)*(m+2)/6 + l*(l+1)/2 + e.d

def ofList (v : List Int) : Poly := basis.zipWith Term.mk v

def verify70 (p q w : List Int) : Bool :=
  decide (p.length = 70 ∧ q.length = 70 ∧ w.length = 70) &&
    verify (ofList p) (ofList q) (ofList w)

theorem basis_length : basis.length = 70 := by decide +kernel
theorem ranks : basis.map Exp.rank = List.range 70 := by decide +kernel
theorem degrees : basis.all (fun e => decide (e.deg ≤ 4)) = true := by decide +kernel

theorem basis_complete (e : Exp) (h : e.deg ≤ 4) : basis[e.rank]? = some e := by
  let R := List.range 5
  have t : R.all (fun a => R.all (fun b => R.all (fun c => R.all (fun d =>
      let v : Exp := ⟨a,b,c,d⟩
      decide (v.deg ≤ 4 → basis[v.rank]? = some v))))) = true := by
    unfold R
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, R] at t
  unfold Exp.deg at h
  exact t e.a (by omega) e.b (by omega) e.c (by omega) e.d (by omega) h

end AASDiag.Sparse
