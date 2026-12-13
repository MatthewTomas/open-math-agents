#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit(0 if __debug__ and sys.version_info >= (3,9) else "Use Python 3.9+ with assertions enabled")'
( cd obstructions
  for f in verify_graphs.py verify_scalars.py verify_wagner.py verify_robust.py verify_near.py verify_difference.py; do python3 "$f"; done )
( cd moment-audit
  for f in check.py check_near.py c7_certificate.py; do python3 "$f"; done )
bash frontier/verify.sh
bash whole/verify.sh
