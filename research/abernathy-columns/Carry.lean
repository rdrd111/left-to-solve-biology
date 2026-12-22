/- A first-order checker for the four correlated error coordinates. -/
namespace AASDiag.Carry

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

structure M where
  a : V
  b : V
  c : V
  d : V

structure Row where
  count : Nat
  input : V
  matrix : M
  radius : V
  output : V

def up (x y : Int) : Int := - (-(x*y) / 1208925819614629174706176)
def dot (m v : V) : Int := up m.a v.a + up m.b v.b + up m.c v.c + up m.d v.d
def act (m : M) (v : V) : V :=
  ⟨dot m.a v, dot m.b v, dot m.c v, dot m.d v⟩

def axes (r : V) : List V :=
  (if r.a = 0 then [] else [⟨r.a,0,0,0⟩]) ++
  (if r.b = 0 then [] else [⟨0,r.b,0,0⟩]) ++
  (if r.c = 0 then [] else [⟨0,0,r.c,0⟩]) ++
  (if r.d = 0 then [] else [⟨0,0,0,r.d⟩])

def charge (v : V) (n : Nat) : V :=
  let e : Int := (n : Int) * 4
  ⟨v.a+e,v.b+e,v.c+e,v.d+e⟩

def width : List V → V
  | [] => ⟨0,0,0,0⟩
  | v::t =>
    let w := width t
    ⟨v.a.natAbs + w.a, v.b.natAbs + w.b, v.c.natAbs + w.c, v.d.natAbs + w.d⟩

def advance (r : Row) (vs : List V) : List V :=
  axes (charge r.radius vs.length) ++ vs.map (act r.matrix)

def ok (r : Row) (vs : List V) : Bool :=
  decide (vs.length = r.count ∧ width vs = r.input ∧ width (advance r vs) = r.output)

def check : List Row → List V → Bool
  | [], _ => true
  | r::rs, vs => ok r vs && check rs (advance r vs)

end AASDiag.Carry
