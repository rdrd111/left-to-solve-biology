"""Extract the original definitions needed for the error-column calculation."""
import sys
from pathlib import Path
from hashlib import sha256
data = Path(sys.argv[1]).read_bytes()
if sha256(data).hexdigest() != '795a5cfb568d8a4cdf3a91e26d855840ec74df664107cbe18298b8cbd006cbe0':
    raise ValueError('Expected the pinned note 18259')
lines = data.decode().split('\n')
def take(a,b): return '\n'.join(lines[a-1:b])+'\n\n'
s = """import AASGrid
import Mathlib.Algebra.BigOperators.Fin
namespace AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
open Grid (Terms up)
noncomputable section
"""
for a,b in [(922,922),(925,926),(1280,1281),(2554,2555),(2662,2674),(3421,3422),
            (3717,3721),(3828,3830),(3885,3902),(3905,3906)]:
    s+=take(a,b)
s+='end Family\n'+take(3953,3962)+'end Panel\nnamespace Fast.Bundle\n'+take(5597,5601)
s+='end Fast.Bundle\nend\nend AGlob.Basin.Peak.Exclusion.FinalCheck.Checks\n'
# Make the unrelated analytic test a free Boolean function of the panel.
# The step guard, recursion and final test themselves are unmodified.
s += """
namespace AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
noncomputable section
abbrev System := Panel → Bool
namespace Panel
def good (p : Panel) (s : System) := s p
variable (p : Panel) (d : Family)
""" + take(3964,3965) + 'end Panel\n' + take(4050,4057)
s += 'end\nend AGlob.Basin.Peak.Exclusion.FinalCheck.Checks\n'
Path('CarrySlice.lean').write_text(s)
