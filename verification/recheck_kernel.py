"""Run as 'lake env python3 verification/recheck_kernel.py' after 'lake build'."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

helpers = Path(__file__).resolve().parent
project = helpers.parent
names = sorted(p.stem for p in project.glob('*.lean'))
with tempfile.TemporaryDirectory(prefix='no-four-kernel-') as tmp:
    scratch = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(scratch) + os.pathsep + os.environ.get('LEAN_PATH',''))
    def compile_file(name):
        source = scratch/(name+'.lean')
        subprocess.run(['lean','--root='+str(scratch),'-DwarningAsError=true','-o',
                        str(scratch/(name+'.olean')),str(source)],env=env,check=True)
    for name in ('KernelReplaySupport','StrictAuditSupport'):
        shutil.copyfile(helpers/(name+'.lean'),scratch/(name+'.lean'))
        compile_file(name)
    (scratch/'AuditClosure.lean').write_text(
        'import ReviewAddendum\nimport StrictAuditSupport\n'
        'set_option maxRecDepth 12000\nset_option maxHeartbeats 0\n'
        'run_cmd IndependentStrictAudit.check #['+','.join(chr(96)+name for name in names)+'] true\n')
    compile_file('AuditClosure')
