cd /home/user/ratetest
S=/home/user/candle-hol4-lean4-study/tools/astra_gateway/astra.py
for k in $(seq 1 25); do
  if ASTRA_GATEWAY=GPT_HH python3 $S probe > up.json 2>up.err; then echo "up after $k tries $(date -u +%T)" >> log; break; fi
  echo "try $k $(date -u +%T) $(cat up.err|head -c 120)" >> log; sleep 60
done
one(){ s=$(date +%s.%N); if [ "$3" = big ]; then (cd /home/user/candle-hol4-lean4-study; ASTRA_GATEWAY=GPT_HH python3 $S ask -o /home/user/ratetest/$1 < /home/user/ratetest/big.md > /dev/null 2>/home/user/ratetest/$1.err); else ASTRA_GATEWAY=GPT_HH python3 $S probe > $1.json 2>$1.err; fi; echo "$2 $1 rc=$? $(python3 -c "print(round($(date +%s.%N)-$s,1))")s $(head -c 150 $1.err)" >> log; }
for n in 3 5 8; do for i in $(seq 1 $n); do one p${n}_$i $n small & done; wait; sleep 5; done
for i in 1 2 3; do one b3_$i 3big big & done; wait
echo done >> log
