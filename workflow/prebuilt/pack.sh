#!/bin/bash
# Pack /root/upstream (polyml, HOL, cakeml; built) into zstd parts under 1.9 GB for a GitHub release
# (GitHub caps a release file at 2 GB). Output: /root/prebuilt/release/.
# Why: tar keeps file times, which is what Holmake compares; .git folders are left out (no workflow reads them,
# the pins are in PREBUILT.json) to keep the download small.
set -euo pipefail
U=/root/upstream; W=/root/prebuilt; OUT=$W/release
rm -rf "$OUT"; mkdir -p "$OUT"
cat > $U/PREBUILT.json <<J
{"hol": "5da890e716bb47caff1dd1adb23f074a83dd9ec2",
 "cakeml": "080a3bdd0ff444663865436b59819714452f969d",
 "poly": "$($U/polyml/bin/poly -v | head -1)",
 "prefix": "$U",
 "os": "$(. /etc/os-release; echo $PRETTY_NAME)",
 "glibc": "$(ldd --version | head -1 | awk '{print $NF}')",
 "built_utc": "$(date -u +%FT%TZ)",
 "target_rows_ok": $(ls $W/done | wc -l),
 "target_rows_failed": $( [ -f $W/failed.tsv ] && wc -l < $W/failed.tsv || echo 0)}
J
cp -f $W/failed.tsv $U/PREBUILT_failed.tsv 2>/dev/null || : > $U/PREBUILT_failed.tsv
tar -C / --exclude='.git' --exclude='root/upstream/polyml-src' -cf - root/upstream \
  | zstd -T0 -10 -q -c | split -b 1900M -d -a 2 - "$OUT/upstream.tar.zst.part"
[ -d $W/exports ] && tar -C $W -cf - exports | zstd -T0 -19 -q -c > "$OUT/exports-m6-m26.tar.zst"
tar -C $W -cf - logs $( [ -f $W/failed.tsv ] && echo failed.tsv ) | zstd -T0 -19 -q -c > "$OUT/build-logs.tar.zst"
cp $U/PREBUILT.json "$OUT/PREBUILT.json"
(cd "$OUT" && sha256sum upstream.tar.zst.part* *.tar.zst PREBUILT.json > SHA256SUMS)
du -sh $U "$OUT"; ls -l "$OUT"
