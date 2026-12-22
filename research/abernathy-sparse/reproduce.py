"""Optional extraction. Review note 17917 first. Takes a local, pinned note4.md.
Builds an instrumented version of its C++ arithmetic in a temporary directory.
Writes the sample file, including inputs before signed trimming."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

data = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest() != '0d239f40498713c1f1ca572e58386fb33792c73b869959f3fd352f37f9bfd3ca':
    raise ValueError('Expected the pinned version of note 17917')
source = data.decode()
cell = '0 878990000000 879050000000 60470000000 95440000000 -400000000 400000000 -200000000 200000000\n'

def instrument(s):
    replacements = [
        ('struct Packed {', 'struct Packed {\n    Terms original{};'),
        ('explicit Packed(const Model& p):err(p.r){',
         'explicit Packed(const Model& p):err(p.r){\n        original=p.a;'),
        ('int s=frac-x.drop-y.drop;',r'''int s=frac-x.drop-y.drop;
    static int call=0;
    ++call;
    if (call<=5 || call%4000==0) {
        std::cerr<<call<<" "<<x.drop<<" "<<y.drop;
        for (auto v:x.original) std::cerr<<" "<<decimal(v);
        for (auto v:y.original) std::cerr<<" "<<decimal(v);
        for (auto v:z) std::cerr<<" "<<decimal(v);
        for (auto v:z) std::cerr<<" "<<decimal(v>>s);
        std::cerr<<"\n";
    }''')]
    for old,new in replacements:
        if s.count(old)!=1:
            raise ValueError(old)
        s=s.replace(old,new)
    return s

with tempfile.TemporaryDirectory() as work:
    for name in ['grid.hpp','field.hpp','comparison.hpp','flow.hpp','event.hpp','check.cpp']:
        s=source.split('### File `cert/'+name+'`\n\n```cpp\n')[1].split('\n```')[0]+'\n'
        Path(work,name).write_text(instrument(s) if name=='grid.hpp' else s)
    subprocess.run(['g++','-std=c++20','-O2','-fsanitize=undefined',
                    '-fno-sanitize-recover=all','-D_GLIBCXX_ASSERTIONS','check.cpp','-o','check'],
                   cwd=work,check=True)
    p=subprocess.run(['./check'],cwd=work,input=cell,text=True,capture_output=True,check=True)
    if 'OK '+cell.strip()+' 65 ' not in p.stdout:
        raise ValueError('Unexpected flight')
    Path('products.txt').write_text(p.stderr)
