"""Optional independent checkers shipped with Lean 4.36.0. No network, no Lake wrapper."""
from pathlib import Path
import json, sys, os, subprocess, tempfile,hashlib
root=Path(__file__).resolve().parents[1]
version=(root/'lean/lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
tools=Path(os.getenv('LEAN_BIN',str(Path.home()/'.elan/toolchains'/version/'bin/lean'))).resolve().parent
source=root/'raw'/('rebuilt.ndjson' if os.environ.get('REBUILT_EXPORT')=='1' else 'solution.ndjson')
with source.open('rb') as f: print('digest',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
cfg={'use_stdin':False,'export_file_path':str(source),'permitted_axioms':['propext','Classical.choice','Quot.sound'],
     'unpermitted_axiom_hard_error':True,'num_threads':2,'nat_extension':True,'string_extension':True}
env=dict(os.environ,LEAN_NUM_THREADS='2',RAYON_NUM_THREADS='2',GOMAXPROCS='2',LEAN_ABORT_ON_PANIC='1')
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'config.json'
    path.write_text(json.dumps(cfg,ensure_ascii=False))
    for name in sys.argv[1:] or ['nanoda_bin','con-leche','con-ron']:
        if name not in ['nanoda_bin','con-leche','con-ron']:raise ValueError(name)
        print('run',name,flush=True)
        subprocess.run([tools/name,path if name=='nanoda_bin' else source],env=env,check=True)
        print('PASS',name,flush=True)
