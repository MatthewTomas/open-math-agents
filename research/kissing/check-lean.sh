#!/bin/bash
set -euo pipefail
dir="$(cd "$(dirname "$0")/obstructions" && pwd)"
cd "$FC"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
mkdir -p "$dir/replay"
for module in RowBound Wagner; do
  lake env lean -R "$dir" -o "$dir/replay/$module.olean" "$dir/$module.lean"
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; leanchecker --verbose "$2"' bash "$dir/replay" "$module"
  echo "Kernel replay passed for $module"
done
