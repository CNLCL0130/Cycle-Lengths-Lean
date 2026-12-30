"""Check every module in dependency order and audit declarations via #print axioms.
Usage from the project root: lake env python3 verify.py
"""
import re,os,shutil,subprocess as sp,sys,concurrent.futures as cf,pathlib
from pathlib import Path
root=Path(__file__).resolve().parent
os.chdir(root)
out=root/'verification'
out.mkdir(exist_ok=True)
build=root/'.verify'
if build.exists():shutil.rmtree(build)
(build/'CycleLengths').mkdir(parents=True)
os.environ['LEAN_PATH']=str(build)+os.pathsep+os.environ.get('LEAN_PATH','')
files=[Path('CycleLengths.lean')]+sorted(Path('CycleLengths').glob('*.lean'))
modules={'.'.join(p.with_suffix('').parts):p for p in files}
def run(args):
    r=sp.run(args,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    if r.returncode:
        print(r.stdout)
        sys.exit(r.returncode)
    return r.stdout
v=run(['lean','--version']).strip()
if 'version 4.19.0,' not in v: sys.exit('Unexpected Lean version '+v)
print(v,flush=True)
todo={}
names=[]
index=[]
for m,p in modules.items():
    s=p.read_text()
    if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b',re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)):
        sys.exit('Forbidden token in '+m)
    todo[m]=set(re.findall(r'^import (CycleLengths\.[\w.]+)',s,re.M))
    ns=[]
    for lineno,line in enumerate(s.splitlines(),1):
        if line.startswith('namespace '): ns.append(line.split()[1])
        if line.startswith('end ') and ns: ns.pop()
        x=re.match(r'^(?:(?:noncomputable|protected) )?(theorem|lemma|def|abbrev|structure|inductive|instance) ([\w.\x27]+)',line)
        if x:
            name='.'.join(ns+[x[2]])
            if name in names:sys.exit('Repeated name: '+name)
            names.append(name)
            index.append(f'{name}\t{x[1]}\t{p}\t{lineno}\n')
reachable=set()
def visit(m):
    if m not in reachable:
        reachable.add(m)
        for d in todo[m]: visit(d)
visit('CycleLengths')
if reachable!=set(modules):sys.exit(f'Unimported modules: {set(modules)-reachable}')
print('All',len(reachable)-1,'source modules imported by CycleLengths.',flush=True)
def compile_one(m):
    p=modules[m]
    log=run(['lean','-DwarningAsError=true','-o',str(build/p.with_suffix('.olean')),str(p)])
    if log.strip():print(log)
    print('PASS',m,flush=True)
    return m
done=set()
with cf.ThreadPoolExecutor(max_workers=int(os.environ.get("LYZ_JOBS","3"))) as ex:
    jobs={}
    while todo or jobs:
        for m in sorted(todo):
            if todo[m]<=done:
                jobs[ex.submit(compile_one,m)]=m
                del todo[m]
        if not jobs:sys.exit(str(todo))
        for f in cf.wait(jobs,return_when=cf.FIRST_COMPLETED)[0]:
            done.add(f.result())
            del jobs[f]
(out/'sources.txt').write_text('name\tkind\tfile\tline\n'+''.join(sorted(index)))
audit=Path('Audit.lean')
audit.write_text('import CycleLengths\n\n'+''.join('#print axioms '+n+'\n' for n in names))
proofs=run(['lean','-DwarningAsError=true',str(audit)])
(out/'axioms.txt').write_text(proofs)
forbids=[]
entries=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",proofs,flags=re.M)
if len(entries)!=len(names):sys.exit(f'Audit size mismatch {len(entries)} vs {len(names)}')
for n,ax in entries:
    bad=set(re.split(r',\s*',ax))-{'','propext','Quot.sound','Classical.choice'}
    if bad:forbids.append((n,bad))
if forbids:sys.exit(str(forbids))
print('Axiom audit passed for',len(names),'declarations. Only propext, Quot.sound and Classical.choice allowed.')
print('An axiom audit does not discharge hypotheses. Check the theorem statements.')
s=run(['lean','-DwarningAsError=true','Statements.lean'])
(out/'statements.txt').write_text(s)
print('Statement listing generated.')
direct=run(['lean','-DwarningAsError=true','Acceptance.lean'])
(out/'acceptance.txt').write_text(direct)
print('Expanded cycle predicate and specified-edge type checks passed.')
from coverage_index import write_index
write_index(out)
check=run(['lean','-DwarningAsError=true','--run','ReplayCheck.lean',
           str(build/'CycleLengths.olean'),*map(str,sorted((build/'CycleLengths').glob('*.olean')))])
(out/'replay.txt').write_text(check)
if 'Kernel replay passed for' not in check: sys.exit('No kernel replay result')
print(check,end='')
