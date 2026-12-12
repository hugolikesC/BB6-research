"""Compare independently computed decimal suffixes to private copies of the target implementations."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TARGET = HERE.parent.parent / "champion"
PROGRAM = """
import json, sys
from residues import solve
from closed import closed_decimal
from moments import moments_decimal
t,s = map(int,sys.argv[1:3])
for k in (1,2,3,6,8,16,20,32,64,100):
    a = solve(k)
    expected = (t%10**k, s%10**k)
    assert (a.time,a.score) == expected == closed_decimal(k) == moments_decimal(k), k
print("All three target implementations match through 100 decimal digits")
"""


def compare(path):
    expected = json.loads(path.read_text())["champion"]["last_100"]
    temp = HERE/".work"
    temp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=temp) as d:
        for name in ("residues.py","closed.py","moments.py"):
            shutil.copyfile(TARGET/name, Path(d)/name)
        subprocess.run([sys.executable,"-B","-E","-s","-c",PROGRAM,expected["T"],expected["N"]],
                       cwd=d, check=True)


if __name__ == "__main__":
    compare(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE/"arithmetic.json")
