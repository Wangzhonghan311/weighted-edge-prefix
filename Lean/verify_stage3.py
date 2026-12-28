"""Rebuild source in a fresh directory and reject open or untrusted results."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, hashlib, os, re, sys
root = Path(__file__).resolve().parent
os.chdir(root)
lean = Path.home()/'.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
if 'LEAN_BIN' in os.environ: lean=Path(os.environ['LEAN_BIN']).resolve()
if not lean.is_file(): raise SystemExit('Set LEAN_BIN to Lean 4.34.1 executable')
spec = '8ececed3da24bbdb1750b5bc35dcbca0035afa2f5857e384f89d6b837e2e8f06'
if hashlib.sha256(Path('Spec.lean').read_bytes()).hexdigest() != spec:
    raise SystemExit('Locked target changed')
math = Path(os.getenv('MATHLIB_DIR',str(root/'.deps/mathlib'))).resolve()
deps = [math, *sorted((math/'.lake/packages').iterdir())]
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
def digest(f): return hashlib.sha256(Path(f).read_bytes()).hexdigest()
pins = Path("stage2.sha256").read_text().splitlines()
if len(pins)!=62: raise SystemExit("wrong baseline count")
for line in pins:
    h,f=line.split()
    if digest(f)!=h: raise SystemExit("Baseline changed: "+f)
snap={f.stem:digest(f) for f in sorted(root.glob("*.lean"))}
if len(snap) != 151: raise SystemExit('Expected 151 local Lean sources')
for line in Path("sources.sha256").read_text().splitlines():
    h,f=line.split()
    if digest(f)!=h: raise SystemExit('Source changed: '+f)
dag=TopologicalSorter({n:{d for d in re.findall(r"(?m)^import (\w+)",Path(n+'.lean').read_text()) if d in snap} for n in snap})
dag.prepare()
modules=[]
print(subprocess.check_output([lean,'--version'],text=True).strip(), flush=True)
if 'version 4.34.1' not in subprocess.check_output([lean,'--version'],text=True): raise SystemExit('wrong Lean')
if subprocess.check_output(['git','-C',math,'rev-parse','HEAD'],text=True).strip()!='d13f23b723b8a846827a245b89c10fc7d3f11612': raise SystemExit('wrong mathlib')
print('Spec SHA256',spec)
print('62 locked modules intact, fresh local build')
print('mathlib',subprocess.check_output(['git','-C',math,'rev-parse','HEAD'],text=True).strip())
allowed = {'propext','Classical.choice','Quot.sound'}
with TemporaryDirectory(dir=root) as work:
    env = dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_NUM_THREADS='2',LEAN_PATH=os.pathsep.join([work]+[str(d/'.lake/build/lib/lean') for d in deps]))
    def compile_text(src, target=None):
        args = [lean,'-j1','-t0']
        if target:
            args += ['-o',str(Path(work)/(target+'.olean')),target+'.lean']
        else:
            args += ['--stdin']
        return subprocess.run(args,input=src,text=True,capture_output=True,env=env,timeout=420)
    def check(out):
        if out.returncode or 'sorryAx' in out.stdout or 'declaration uses' in out.stdout:
            raise SystemExit((out.stdout+out.stderr)[-3000:])
        qs = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",out.stdout)
        for q in qs:
            if set(x.strip() for x in q.split(',') if x.strip()) - allowed:
                raise SystemExit('unapproved axioms '+q)
        return len(qs)
    count=0
    def build(name):
        body=Path(name+'.lean').read_text()
        if re.search(r'\b(?:axiom|unsafe|opaque|admit|sorry|native_decide|sorryAx|implemented_by|run_cmd)\b',body):
            raise SystemExit('review required '+name)
        if digest(name+'.lean')!=snap[name]: raise SystemExit('source edited '+name)
        result = compile_text(None,name)
        if result.returncode: print(name,'FAILED',flush=True)
        n = check(result)
        return n
    with ThreadPoolExecutor(max_workers=3) as pool:
      while dag.is_active():
       batch = dag.get_ready()
       for name,n in zip(batch,pool.map(build,batch)):
        modules.append(name)
        dag.done(name)
        count+=n
        print(name,'ok',n,'axiom reports',flush=True)
    print('Modules',len(modules),'Total axiom reports',count,flush=True)
    negatives = [
        ('Original','≤ (2 : ℝ)^320','< (2 : ℝ)^320','asserting strict prefix inequality'),
        ('Original','l ≤ t.val + 1 ∧ t.val + 1 ≤ u','l ≤ t.val + 1 ∧ t.val + 1 < u','missing last column'),
        ('SparseMain','sparse_of_target main','sparse_of_target','missing main proof'),
        ('Grid','u = v ∨ u+a ≤ v ∨ v+a ≤ u','True','one arithmetic grid'),
        ('Cross','p.early e = p.early f → e = f','True','one equal-key label'),
        ('Rounds','tot L (b.slots i) ≤ b.g i','True','early expense cap'),
        ('Series','2^(idx i)*b.invU i ≤ 3','True','bin size'),
        ('Combine','Z ≤ 2 * avg d d.z','True','hit probability'),
        ('Endpoint','(2 : ℝ)^320','(2 : ℝ)^320 + 1','sufficient prefix bound'),
        ('TreePrice','8*d > 15*D','8*d > 17*D','profit threshold'),
        ('Loss','2 * ∑ t, weighted v p t ≤ M p','3 * ∑ t, weighted v p t ≤ M p','weighted losses'),
        ('Normalize','80 * rowCost p i','79 * rowCost p i','normalization proof sensitivity'),
        ('Screen','262144 * shrink p (v t).i t ≤ L','True','left-end loss cap'),
        ('Payment','≤ 2^63*Z)','≤ 2^63*Z + 1)','unfunded payment'),
        ('CubeTilt','≤ 4 * mass (K w A S)','≤ 3 * mass (K w A S)','row deletion cost'),
        ('CubeBoundary','≤ 3/200 * mass F','≤ 1/200 * mass F','boundary allowance'),
        ('TerminalClosed','1/200 * mass','0/200 * mass','translation allowance')]
    def negative(row):
        name,old,new,title=row
        src=Path(name+'.lean').read_text()
        if old not in src: raise SystemExit('mutator absent '+name)
        test=compile_text(src.replace(old,new))
        if test.returncode==0 or 'error' not in test.stdout or 'unknownIdentifier' in test.stdout or 'unexpected token' in test.stdout:
            raise SystemExit('negative control failed '+title)
        return ('rejected:',title, next(x for x in test.stdout.splitlines() if 'error' in x)[:155])
    with ThreadPoolExecutor(3) as pool:
        for x in pool.map(negative,negatives): print(*x,flush=True)
    # A syntactically valid proposition alone is insufficient. This checks
    # for a closed term, not just a declaration of the proposition.
    imports=''.join('import '+n+'\n' for n in modules)
    joint=compile_text(imports+'#check EdgePrefix.Target\n#check Rounds.assembled\n')
    check(joint)
    print('Joint imports ok',flush=True)
    import json
    audit=compile_text(imports+Path('AuditStage3.txt').read_text().replace('__MODULES__','#'+json.dumps(modules)))
    check(audit)
    if 'theorem declarations' not in audit.stdout: raise SystemExit('audit failed')
    print(audit.stdout.strip(), flush=True)
    queries=['EdgePrefix.treeBound','EdgePrefix.prefixBound','EdgePrefix.jointBound','EdgePrefix.g_iff','EdgePrefix.gapBound','EdgePrefix.uniformBound','EdgePrefix.sparseBound','EdgePrefix.original','EdgePrefix.RealTree.terminalClosed','RoundSample.geometryClosed','EdgePrefix.RealTree.roundClosed','Rounds.core','EdgePrefix.target_of_trees','EdgePrefix.two_sparse_real','EdgePrefix.RealTree.gain','EdgePrefix.RealTree.paid','EdgePrefix.RealTree.conditional_target','BadColumns.full_count','BadColumns.all_tests','RunInput.observed','RunInput.Execution.firstCrossing','AltGrid.core']
    report=compile_text(imports+''.join('#print axioms '+ty+'\n' for ty in queries)+'#check EdgePrefix.RealTree.conditional_target\n')
    if check(report)!=len(queries): raise SystemExit('missing joint report')
    print(report.stdout.strip())
    end=compile_text(Path('VerifyTarget.txt').read_text())
    if check(end)!=4: raise SystemExit('missing end-to-end report')
    print(end.stdout.strip(),flush=True)
    more=compile_text('import SparseMain\n#print EdgePrefix.SparseTarget\n#check EdgePrefix.sparseMain\n#print axioms EdgePrefix.sparseMain\n')
    if check(more)!=1: raise SystemExit('missing corollary')
    print(more.stdout.strip(),flush=True)
    if snap!={f.stem:digest(f) for f in sorted(root.glob('*.lean'))}: raise SystemExit('files changed; rerun')
    if '--replay' in sys.argv:
        subprocess.run([lean.with_name('leanchecker'),'--fresh','-v','FiveClaims'],env=env,check=True)
        print('Fresh kernel replay succeeded for FiveClaims (imports Original and Main)')
    print('PASS including original Target, GapTarget and SparseTarget', flush=True)
