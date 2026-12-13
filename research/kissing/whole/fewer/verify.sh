#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for script in classify cuts eleven nine roots overlap; do
  python3 -B "$script.py" | diff -u "$script.log" -
  printf '%s passed\n' "$script"
done
