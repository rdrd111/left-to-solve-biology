"""Optional trace generator. Only use after inspecting the pinned C++ source."""
from pathlib import Path
import hashlib, sys, tempfile, subprocess

data = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest() != '0d239f40498713c1f1ca572e58386fb33792c73b869959f3fd352f37f9bfd3ca':
    raise ValueError('Expected the pinned version of note 17917')
source = data.decode()
cell = '0 878990000000 879050000000 60470000000 95440000000 -400000000 400000000 -200000000 200000000\n'

def instrument(s):
    mark='        insist(inside);'
    if s.count(mark)!=1: raise ValueError(mark)
    s=s.replace(mark,mark+r"""
        std::cerr << columns.size();
        for (auto v:bound) std::cerr<<" "<<decimal(v);
        for (auto row:M.at_one) for (auto v:row) std::cerr<<" "<<decimal(v);
        for (auto v:radius) std::cerr<<" "<<decimal(v);""")
    mark='        insert(radius);'
    if s.count(mark)!=1: raise ValueError(mark)
    return s.replace(mark,mark+r"""
        for (auto v:bound) std::cerr<<" "<<decimal(v);
        std::cerr<<"\n";""")

with tempfile.TemporaryDirectory() as work:
    for name in ['grid.hpp','field.hpp','comparison.hpp','flow.hpp','event.hpp','check.cpp']:
        s=source.split('### File `cert/'+name+'`\n\n```cpp\n')[1].split('\n```')[0]+'\n'
        Path(work,name).write_text(instrument(s) if name=='comparison.hpp' else s)
    subprocess.run(['g++','-std=c++20','-O2','-fsanitize=undefined',
                    '-fno-sanitize-recover=all','-D_GLIBCXX_ASSERTIONS','check.cpp','-o','check'],
                   cwd=work,check=True)
    p=subprocess.run(['./check'],cwd=work,input=cell,text=True,capture_output=True,check=True)
    if 'OK '+cell.strip()+' 65 ' not in p.stdout or len(p.stderr.splitlines()) != 65:
        raise ValueError('Unexpected flight')
    Path('carry.txt').write_text(p.stderr)
