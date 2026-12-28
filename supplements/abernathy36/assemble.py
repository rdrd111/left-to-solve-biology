"""Generate a standalone comparison or a companion to the merged proof."""
import argparse, hashlib
from pathlib import Path
here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument('main',type=Path, help='Lean proof from upstream merge 52057dc')
p.add_argument('alternative',type=Path, help='Lean proof from rdrd111 a078f66')
p.add_argument('--mode',choices=['compare','both','bounds'],default='compare')
args = p.parse_args()
a = args.alternative.read_bytes()
b = args.main.read_bytes()
assert hashlib.sha256(a).hexdigest() == 'cf01ebbd4bb21a9b44cf9e38d2557ac54f09c8723e82223066aaa4ca106b530f'
assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest() == '6ea9447cc5b4ec6ebe2686cee00415c868e12bd3'
base = b.decode()
alt = a.decode().split('\nnamespace Bio.oncolytic_virotherapy_abernathy_conjecture\n')[0]
assert 'theorem convergence_including_boundary' in alt
bounds = (here/'Bounds.lean').read_text()
bridge = (here/'Bridge.lean').read_text()
blocks = base[base.index('namespace AAS.Charpoly4'):base.index('end AAS.Threshold')+len('end AAS.Threshold')]
if args.mode == 'compare':
    print(alt)
    print('set_option maxHeartbeats 6000000\nsection')
    print(blocks)
    print('end')
else:
    print(base)
    if args.mode == 'both':
        print('\nsection')
        print(alt.split('import Mathlib.Analysis.Calculus.LocalExtr.Basic\n',1)[1])
        print('end')
    print('set_option maxHeartbeats 6000000')
print(bounds)
print('#print axioms AAS.Threshold.N0_bounds36')
if args.mode != 'bounds':
    print(bridge)
    print('#print axioms AAS.Threshold.closed_at_threshold')
