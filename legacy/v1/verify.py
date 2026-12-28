# SPDX-License-Identifier: Apache-2.0
"""Compare all outputs and require deliberate algebra errors to fail."""
from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
mutations={
 'potential':('2-2*beta**2-a*a','2-2*beta**2+a*a'),
 'tree':('M+=d','M+=d if h<L else 0'),
 'branches':('F(sig,5*p)','F(sig,6*p)'),
 'thresholds':('(A*u-B*v)/(8*H)','(A*u+B*v)/(8*H)')}
for name,(old,new) in mutations.items():
    code=(root/(name+'.py')).read_text()
    if code.count(old)!=1: raise ValueError(old)
    def run(src):
        return subprocess.run([sys.executable,'-I','-S','-B','-c',src],capture_output=True,text=True)
    clean=run(code)
    if clean.returncode or clean.stdout!=(root/(name+'.txt')).read_text():raise RuntimeError(name,clean.stderr)
    fault=run(code.replace(old,new))
    if not fault.returncode or 'AssertionError' not in fault.stderr:raise RuntimeError(name,fault.stderr)
    print(name,'match, deliberate fault rejected')
