from pathlib import Path
import sys
p=Path(__file__).resolve().parent
s=Path(sys.argv[1]).read_text()
s=s[:s.index('def bands(')]+(p/'pair.inc').read_text()+'\n'+s[s.index('def check(base):'):]
Path(sys.argv[2]).write_text(s)
