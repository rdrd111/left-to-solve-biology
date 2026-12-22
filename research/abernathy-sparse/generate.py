"""Translate literal rows to Lean propositions. No product computed in Python."""
from pathlib import Path

def vector(v):
    assert len(v)==70
    return '[\n  '+',\n  '.join(', '.join(map(str,v[i:i+5])) for i in range(0,70,5))+']'

rows=Path('products.txt').read_text().splitlines()
assert len(rows)==13
text='''import Scale

namespace AASDiag.Sparse.Samples
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem replay (p q w out : List Int) (k l : Nat)
    (test : certify p q k l w = true)
    (observed : rescale (80-k-l) w = out) :
    ∀ i : Nat, i < 70 → out[i]? = some (reference p q k l i) := by
  rw [← observed]
  exact (certify_sound p q k l w test).2.2.2.2

'''
for row, expected in zip(rows,[1,2,3,4,5,*range(4000,32001,4000)],strict=True):
    n,k,l,*v=map(int,row.split())
    assert len(v)==280 and n==expected and 0<=k<=39 and 0<=l<=39
    for name,i in zip(['p','q','w','out'],[0,70,140,210],strict=True):
        text+=f'def {name}{n} : List Int := '+vector(v[i:i+70])+'\n'
    text+=f'''theorem sample{n} : ∀ i : Nat, i < 70 →
    out{n}[i]? = some (reference p{n} q{n} {k} {l} i) :=
  replay p{n} q{n} w{n} out{n} {k} {l} (by decide +kernel) (by decide +kernel)
#print axioms sample{n}

'''
text+=f'''theorem wrong : certify p32000 q32000 {k} {l}
    (w32000.set 0 (w32000[0]! + 1)) = false := by decide +kernel
#print axioms wrong
end AASDiag.Sparse.Samples
'''
Path('Samples.lean').write_text(text)
