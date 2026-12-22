from pathlib import Path
import sys
rows=[list(map(int,l.split())) for l in Path('carry.txt').read_text().splitlines()]
assert len(rows)==65 and all(len(r)==29 for r in rows)
def vec(x):return '⟨'+','.join(map(str,x))+'⟩'
def row(r):
    M='⟨'+','.join(vec(r[i:i+4]) for i in range(5,21,4))+'⟩'
    return '⟨'+','.join([str(r[0]),vec(r[1:5]),M,vec(r[21:25]),vec(r[25:])])+'⟩'
def propagate(q,vs):
    def up(x,y):return -((-x*y)//2**80)
    matrix=[q[i:i+4] for i in range(5,21,4)]
    radius=[z+4*len(vs) for z in q[21:25]]
    fresh=[[z if j==i else 0 for j in range(4)] for i,z in enumerate(radius) if z]
    return fresh+[[sum(up(x,y) for x,y in zip(m,v)) for m in matrix] for v in vs]

s='''import Segments
namespace AASDiag.Carry
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
'''
s+=f'def start : V := {vec(rows[0][1:5])}\n'
vs=[[z if j==i else 0 for j in range(4)] for i,z in enumerate(rows[0][1:5]) if z]
for i in range(5):
    chunk=rows[i*13:(i+1)*13]
    s+=f'def part{i} : List Row := [\n  '+',\n  '.join(map(row,chunk))+']\n'
    for q in chunk:vs=propagate(q,vs)
    prev='(axes start)' if i==0 else f'mid{i}'
    if i<4:
        s+=f'def mid{i+1} : List V := [\n  '+',\n  '.join(map(vec,vs))+']\n'
        s+=f'theorem block{i} : segment part{i} {prev} mid{i+1} = true := by decide +kernel\n'
    else:
        s+=f'theorem block{i} : check part{i} {prev} = true := by decide +kernel\n'
    s+=f'#print axioms block{i}\n'
s+="""
def traceRows := part0 ++ (part1 ++ (part2 ++ (part3 ++ part4)))
theorem passed : check traceRows (axes start) = true :=
  join block0 (join block1 (join block2 (join block3 block4)))
theorem size : traceRows.length = 65 := by decide +kernel
theorem wrong : check part1 (mid1.drop 1) = false := by decide +kernel
#print axioms passed
#print axioms size
#print axioms wrong
end AASDiag.Carry
"""
Path('Trace.lean').write_text(s)
