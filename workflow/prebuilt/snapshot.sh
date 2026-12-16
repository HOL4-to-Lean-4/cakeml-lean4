#!/bin/bash
# Incremental snapshot of a running build, so that a reclaimed VM does not mean starting from zero.
#   bash snapshot.sh baseline -> only records the present files (run once after unpacking on a new VM)
#   bash snapshot.sh N      -> /root/ckpt/inc-N.tar.zst (files new or changed since the last call) + .sha256
# Resume on a new VM: unpack all inc-*.tar.zst in order with `tar -C / -xpf`, then run build_all.sh.
# Why files younger than 2 minutes wait for the next snapshot: they may be half written, and Holmake would trust a
# truncated file with a recent time. A missing file is safe, because Holmake rebuilds it.
set -euo pipefail
N=${1:?number}; C=/root/ckpt; mkdir -p $C; touch $C/last.lst
command -v zstd >/dev/null || apt-get install -y zstd >/dev/null
find /root/upstream /root/prebuilt \( -name .git -o -path /root/upstream/polyml-src -o -path /root/upstream/cakeml/par \
  -o -path /root/prebuilt/release \) -prune -o \( -type f -o -type l \) -mmin +2 -printf '%p\t%s\t%T@\n' | LC_ALL=C sort > $C/now.lst
[ "$N" = baseline ] && { mv $C/now.lst $C/last.lst; echo "baseline files=$(wc -l < $C/last.lst)"; exit 0; }
LC_ALL=C comm -13 $C/last.lst $C/now.lst | cut -f1 > $C/files.lst
tar --format=posix --ignore-failed-read -C / -cf - -T <(sed 's,^/,,' $C/files.lst) | zstd -T2 -6 -q -f -o $C/inc-$N.tar.zst
mv $C/now.lst $C/last.lst
(cd $C && sha256sum inc-$N.tar.zst > inc-$N.sha256)
echo "snapshot $N files=$(wc -l < $C/files.lst) bytes=$(stat -c %s $C/inc-$N.tar.zst) sha=$(cut -d' ' -f1 $C/inc-$N.sha256)"
