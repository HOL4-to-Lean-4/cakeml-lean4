#!/bin/bash
# Test of check_frozen.py (no model, no lake): untouched copy passes; changed / deleted / non-append edits fail; appends pass.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"; W="$(dirname "$HERE")"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
fail=0
mkdir -p "$T/base/CakeML" "$T/root/BASE_APPEND"
printf 'def a := 1\n' > "$T/base/CakeML/A.lean"; printf 'import CakeML.A\n' > "$T/base/CakeML.lean"
printf 'hol4\tlean\tkind\nx$a\tX.a\tconst\n' > "$T/base/NAMES.tsv"
( cd "$T/base" && for f in CakeML/A.lean CakeML.lean NAMES.tsv; do echo "$(sha256sum "$f" | cut -d' ' -f1)  $f"; done ) > "$T/root/BASE.sha256"
cp "$T/base/CakeML.lean" "$T/base/NAMES.tsv" "$T/root/BASE_APPEND/"
t() { # t <name> <expected rc>
  python3 "$W/check_frozen.py" "$T/root/BASE.sha256" "$T/w" > "$T/out" 2>&1; rc=$?
  if [ $rc -eq $2 ]; then echo "PASS  $1 (exit $rc)"; else echo "FAIL  $1 (exit $rc, wanted $2)"; cat "$T/out"; fail=1; fi
}
fresh() { rm -rf "$T/w"; cp -R "$T/base" "$T/w"; }
fresh; t "untouched copy" 0
fresh; printf 'import CakeML.B\n' >> "$T/w/CakeML.lean"; printf 'x$b\tX.b\tconst\n' >> "$T/w/NAMES.tsv"; echo 'def b := 2' > "$T/w/CakeML/B.lean"; t "appends and new file" 0
fresh; printf 'import CakeML.B\nimport CakeML.A\n' > "$T/w/CakeML.lean"; t "CakeML.lean with import inserted" 0
fresh; echo 'def a := 2' > "$T/w/CakeML/A.lean"; t "changed base module" 1
grep -q "CHANGED CakeML/A.lean" "$T/out" || { echo "FAIL  violation line"; fail=1; }
fresh; rm "$T/w/CakeML/A.lean"; t "deleted base module" 1
fresh; printf 'hol4\tlean\tkind\nx$a\tX.a2\tconst\n' > "$T/w/NAMES.tsv"; t "NAMES.tsv row edited" 1
fresh; : > "$T/w/CakeML.lean"; t "CakeML.lean import removed" 1
exit $fail
