#!/bin/sh
# Queues Lean compiles so the machine is not exhausted. Separate pools, so one job never waits on another:
#   targets of Vendor/Whole/Dec24/GravityLaw use the pool "g" (2 at a time), targets of Vendor/Whole/Dec24/PackingJoins the
#   pool "k" (2 at a time), targets of Vendor/Whole/Dec24/FourRows the pool "r" (1 at a time), targets of
#   Vendor/Whole/Dec24/SpectralShtuka the pool "s" (1 at a time), targets of Vendor/Whole/Dec24/WittRoots the pool "x"
#   (2 at a time), targets of Vendor/Whole/Dec14/LeechLattice/SP (the
#   Sphere-Packing port) the pool "v" (3 at a time), targets of Ports/OpenaiErh (modules OAI.*) and of
#   Vendor/Whole/Dec24/DensityFunctional the pool "o" (2 at a time), targets of Vendor/Whole/Dec24/LehmerClasses the pool "l"
#   (1 at a time), targets of Vendor/Whole/Dec25/ToricCode the pool "t" (2 at a time); every other target uses the pool "p"
#   (2 at a time).
#   sh scripts/lean_queue.sh path/to/File.lean   -> lake env lean on the file
#   sh scripts/lean_queue.sh Module.Name         -> lake build of the module
#   BATCH=1 sh scripts/lean_queue.sh M1 M2      -> one lake build of all the modules named (lake starts once; as many Lean
#                                                  processes as modules, so name at most 2), inside scripts/memguard.sh
#                                                  (MEMFLOOR MB free, MEMCAP MB per Lean process; exit 124 when it stops)
# Exit status and output are Lean's.
# The braces make sh read the whole script before it runs, so editing this file does not break the jobs already waiting in it.
{
cd "$(dirname "$0")/.." || exit 2
case "$1" in
  *Vendor/Whole/Dec24/GravityLaw*|*Vendor.Whole.Dec24.GravityLaw*) POOL=g; SLOTS=${SLOTS:-2} ;;
  *Vendor/Whole/Dec24/PackingJoins*|*Vendor.Whole.Dec24.PackingJoins*) POOL=k; SLOTS=${SLOTS:-2} ;;
  *Vendor/Whole/Dec24/FourRows*|*Vendor.Whole.Dec24.FourRows*) POOL=r; SLOTS=${SLOTS:-1} ;;
  *Vendor/Whole/Dec24/SpectralShtuka*|*Vendor.Whole.Dec24.SpectralShtuka*) POOL=s; SLOTS=${SLOTS:-1} ;;
  *Vendor/Whole/Dec24/WittRoots*|*Vendor.Whole.Dec24.WittRoots*) POOL=x; SLOTS=${SLOTS:-2} ;;
  *Vendor/Whole/Dec24/DeBruijnStrip*|*Vendor.Whole.Dec24.DeBruijnStrip*|*Vendor/Whole/Dec24/GolayTheta*|*Vendor.Whole.Dec24.GolayTheta*|*Vendor/Whole/Dec24/SixteenEuler*|*Vendor.Whole.Dec24.SixteenEuler*|*Vendor/Whole/Dec24/TwistHasse*|*Vendor.Whole.Dec24.TwistHasse*|*Vendor/Whole/Dec24/PrimeErrors*|*Vendor.Whole.Dec24.PrimeErrors*|*Vendor/Whole/Dec24/SorryFill*|*Vendor.Whole.Dec24.SorryFill*|*Vendor/Whole/Dec24/LeechIsometry*|*Vendor.Whole.Dec24.LeechIsometry*) POOL=w; SLOTS=${SLOTS:-2} ;;
  *Vendor/Whole/Dec14/LeechLattice/SP/*|*Vendor.Whole.Dec14.LeechLattice.SP.*) POOL=v; SLOTS=${SLOTS:-3} ;;
  *Vendor/Whole/Dec24/LehmerClasses*|*Vendor.Whole.Dec24.LehmerClasses*) POOL=l; SLOTS=${SLOTS:-1} ;;
  *Ports/OpenaiErh/*|OAI.*|*Vendor/Whole/Dec24/DensityFunctional*|*Vendor.Whole.Dec24.DensityFunctional*) POOL=o; SLOTS=${SLOTS:-2} ;;
  *Vendor/Whole/Dec25/ToricCode*|*Vendor.Whole.Dec25.ToricCode*) POOL=t; SLOTS=${SLOTS:-2} ;;
  *) POOL=p; SLOTS=${SLOTS:-2} ;;
esac
DIR=.lake/lean_queue
mkdir -p "$DIR"
free_gb() { vm_stat | awk '/Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {printf "%d", s*16384/1073741824}'; }
slot=""
waited=0
while [ -z "$slot" ]; do
  i=1
  while [ "$i" -le "$SLOTS" ]; do
    s="$DIR/${POOL}_$i"
    if [ -d "$s" ]; then
      pid=$(cat "$s/pid" 2>/dev/null)
      if [ -n "$pid" ] && ! kill -0 "$pid" 2>/dev/null; then rm -rf "$s"; fi
    fi
    if mkdir "$s" 2>/dev/null; then echo $$ > "$s/pid"; slot="$s"; break; fi
    i=$((i + 1))
  done
  [ -z "$slot" ] && sleep 7
done
trap 'rm -rf "$slot"' EXIT INT TERM
while [ "$(free_gb)" -lt 5 ] && [ "$waited" -lt 1200 ]; do sleep 15; waited=$((waited + 15)); done
status=0
if [ -n "$BATCH" ]; then
  sh scripts/memguard.sh "${MEMFLOOR:-7000}" "${MEMCAP:-14000}" 3600 lake build "$@"
  exit $?
fi
for target in "$@"; do
  case "$target" in
    *.lean) perl -e 'alarm shift; exec @ARGV' 2400 lake env lean "$target" || status=$? ;;
    *)      perl -e 'alarm shift; exec @ARGV' 3600 lake build "$target" || status=$? ;;
  esac
done
exit $status
}
