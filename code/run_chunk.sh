#!/bin/sh
# One chunk (<= 25 min) of the exhaustive search on two cores, niced, resumable.
# usage: run_chunk.sh N1     (processes all N <= N1 not yet in results/search_{odd,even}.txt)
cd "$(dirname "$0")/.." || exit 1
N1=${1:-400}
nice -n 19 code/shift_search 1 "$N1" 2 results/search_odd.txt 1500 > results/violations_odd.txt.tmp 2>&1 &
echo $! > results/odd.pid
nice -n 19 code/shift_search 2 "$N1" 2 results/search_even.txt 1500 > results/violations_even.txt.tmp 2>&1 &
echo $! > results/even.pid
wait
cat results/violations_odd.txt.tmp >> results/violations_odd.txt
cat results/violations_even.txt.tmp >> results/violations_even.txt
rm -f results/violations_*.tmp results/odd.pid results/even.pid
