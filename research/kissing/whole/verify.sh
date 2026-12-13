#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit(0 if __debug__ and sys.version_info >= (3,9) else "Use Python 3.9+ with assertions enabled")'
( cd chord
  shasum -a 256 -c SHA256SUMS > /dev/null
  python3 exact3.py stage2.gz
  python3 independent.py stage2.gz )
( cd dual
  python3 balanced.py )
( cd cycle
  python3 mixed.py )
( cd ring
  shasum -a 256 -c SHA256SUMS > /dev/null
  python3 verify.py generalized12.gz )
( cd dual
  python3 stress.py )
bash fewer/verify.sh
echo "All arithmetic checks in whole passed."
