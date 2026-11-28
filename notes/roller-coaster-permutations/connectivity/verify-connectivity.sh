#!/usr/bin/env bash
set -eu
sources=$(cd "$(dirname "$0")" && pwd)
artifacts=$(mktemp -d)
trap 'rm -r -- "$artifacts"' EXIT
if printenv LEAN_PATH >/dev/null; then
  export LEAN_PATH="$artifacts:$LEAN_PATH"
else
  export LEAN_PATH="$artifacts"
fi
for name in Ratio ConnectivityExchange InversionCut ConnectivityCut ConnectivityMain SharpFour
do
  printf '%s\n' "$name"
  lake env lean --root="$sources" -o "$artifacts/$name.olean" "$sources/$name.lean"
done
