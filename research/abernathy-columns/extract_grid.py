"""Reproduce the full Grid module and a small AASProgram interface for tests."""
from hashlib import sha256
from pathlib import Path
import sys


def pinned(path, digest):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f'Unexpected SHA-256 for {path}')
    return data


def part(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i)]


five = pinned(sys.argv[1], '1d8e5829697e4f49f6a4554f61b15d7e1b8d6ffc713b0e497adf99bccbc54880')
grid = five.split(b'### File `AASGrid`\n\n```lean\n', 1)[1].split(b'\n```\n', 1)[0] + b'\n'
if sha256(grid).hexdigest() != '86799cc4a99cc688558ec0adc1f0461ca337ebd57f387ca69c99819a990cbf23':
    raise ValueError('Unexpected AASGrid source')
Path('AASGrid.lean').write_bytes(grid)
print('Verified AASGrid.lean,', len(grid), 'bytes')

eight = pinned(sys.argv[2], '795a5cfb568d8a4cdf3a91e26d855840ec74df664107cbe18298b8cbd006cbe0')
program = part(eight.decode(), '### File `results/AASProgram.lean`', '### File `results/AASReturn.lean`')
# Preserve the actual declarations in their own namespace. Do not stub the rest
# of the program or introduce any axioms. Only Block.times needs this fixture.
source = """import AASGrid
namespace AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
open Grid (Terms)
noncomputable section
"""
source += part(program, 'abbrev PM := Grid.Model', 'abbrev PMVec')
source += part(program, 'def shift (a : Terms)', 'theorem shift_ok')
source += part(program, 'structure Block where', 'def pure (p : PM)')
source += part(program, 'def times (x y : Block)', 'def scalar (r : Disc)')
source += """end Block
end
end AGlob.Basin.Peak.Exclusion.FinalCheck.Checks
"""
Path('ProgramSlice.lean').write_text(source)
print('Extracted the Block.times interface from AASProgram')
