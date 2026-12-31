#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp WilsonSignedEdge4D.lean Audit.lean "$work/"
(
  cd "$work"
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  lean --version
  lean -j1 -o WilsonSignedEdge4D.olean WilsonSignedEdge4D.lean
  lean -j1 Audit.lean | tee audit-current.log
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' audit-current.log)" -eq 11
)
python3 check_signed.py
