export LC_ALL=C
cd "/c/Users/Edwin Boston/OneDrive/Desktop/III" || exit 9
set -eu
dir="/c/Users/Edwin Boston/Documents/ChatGPT/III-Recovery-01a2b781"
mkdir -p "$dir/beb73b"
git archive beb73b709b -- 'STDLIB/build/paramone/day.book*' 'STDLIB/iii/aether/choane.iii' 'EXPORT/dioskouroi' | tar -xf - -C "$dir/beb73b"
cd "$dir/III-Reproduction-Kit"
for k in resident wilson discover graphs; do
  options=()
  case "$k" in
    resident) options=(--repo ../beb73b);;
    graphs) options=(--repo ../beb73b --v18);;
  esac
  /c/Python314/python.exe -B -X utf8 "$k".py "${options[@]}" > "../$k.rerun" 2>&1 || { tail -12 "../$k.rerun"; exit 1; }
  echo "$k rc=0"
  f=$k; if test "$f" = discover;then f=ordered;fi
  diff -u --strip-trailing-cr "$f".log "../$k.rerun" | head -12
done