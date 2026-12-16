#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
LEAN="${LEAN:-lean}"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
"$LEAN" --version
while IFS= read -r module; do
  printf 'Checking %s\n' "$module"
  "$LEAN" -o "$module.olean" "$module.lean"
done < modules.txt
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cp CheckAxioms.in "$tmp"
"$LEAN" "$tmp"
if [[ -f Solution.lean && -f CheckRegistry.in ]]; then
  "$LEAN" -o Solution.olean Solution.lean
  cp CheckRegistry.in "$tmp"
  "$LEAN" "$tmp"
fi
