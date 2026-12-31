#!/usr/bin/env bash
set -e -o pipefail
W="/c/Users/Edwin Boston/Documents/ChatGPT/Healing-Locality-6b3101ff"
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III/LEAN/aperanton"
job0=$(stat -c %Y "$W/original.log")
deadline=$((1798385085+2380))
git rev-parse HEAD > "$W/lean-head.txt"
lake env lean "$W/NegativeControl.lean" > "$W/NegativeControl.out" 2>&1 && exit 23 || rc=$?
echo "negative control $rc $(date -Is)"
echo "continuation $(date -Is)"
corner=Aperanton/CornerAverageReadsAndSupportedHealing4D.lean
tower=Aperanton/BufferedRepairTower4D.lean
probe(){
  local i="$1"
  { grep '^import ' "$corner"; grep '^import ' "$tower" | grep -v 'import Aperanton.CornerAverageReadsAndSupportedHealing4D'
    grep -v '^import ' "$corner"; grep -v '^import ' "$tower"; } > "$W/Combined$i.lean"
  timeout "$left" lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false "$W/Combined$i.lean" > "$W/probe$i.log" 2>&1
}
compile(){
  local f
  for f in "$corner" "$tower"; do
    left=$((deadline-EPOCHSECONDS))
    if (( left <= 45 )); then return 19; fi
    echo "checking $f $(date -Is)"
    timeout "$left" lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true "$f" -o ".lake/build/lib/lean/${f%.lean}.olean" || return $?
    echo "built $f $(date -Is)"
  done
}
for i in {1..12}; do
  left=$((deadline-EPOCHSECONDS))
  if (( left <= 100 )); then exit 19; fi
  echo "checking extension $i $(date -Is)"
  log="$W/probe$i.log"
  if probe "$i"; then
    echo "preflight $i green $(date -Is)"
    log="$W/new$i.log"
    left=$((deadline-EPOCHSECONDS))
    if (( left < 90 )); then exit 19; fi
  fi
  if [[ "$log" = "$W/new$i.log" ]] && compile > "$log" 2>&1; then
    echo "built extension $i $(date -Is)"
    left=$((deadline-EPOCHSECONDS))
    if (( left < 30 )); then exit 19; fi
    timeout "$left" lake env lean "$W/CheckAll.lean" > "$W/axioms$i.log" 2>&1
    echo "axiom check $i $(date -Is)"
    exit 0
  else
    echo "extension $i diagnostics $(date -Is)"
    grep -E 'error:|[.]lean:[0-9]+:[0-9]+: error' "$log" | head -40 || :
  fi
  until_t=$((EPOCHSECONDS+135))
  while [[ ! -f "$W/recheck$i" ]] && ((EPOCHSECONDS<until_t)); do sleep 2; done
  [[ -f "$W/recheck$i" ]] || exit 1
done
exit 8
