#!/bin/bash
# Verification requires Python 3.9 or newer, with no third-party packages.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 - <<'PY'
import subprocess,sys
from pathlib import Path
if not __debug__ or sys.version_info < (3,9):
    raise RuntimeError("Use Python 3.9 or newer with assertions enabled")
for stem in ("graphs","cycle"):
    data=subprocess.check_output([sys.executable,stem+".py"])
    assert data==Path(stem+".log").read_bytes(),stem
    print(data.decode(),end="")
PY
python3 edge.py
python3 optimized.py
( cd noncycle && python3 exact.py 1 6 )
( cd sdp && python3 exact4.py 4 && python3 independent.py )
( cd noncycle/reduced && python3 exact4.py 5 && python3 independent.py )
( cd sdp/chord95 && python3 exact3.py 3 )
( cd circulant && python3 certificate.py && python3 cube75.py && python3 harmonic.py )
echo 'All seven-point certificate checks passed.'
