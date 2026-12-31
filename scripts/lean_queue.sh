#!/bin/sh
# Queues Lean compiles so the machine is not exhausted. Separate pools, so one job never waits on another:
#   targets of Vendor/Whole/Dec24/GravityLaw use the pool "g" (2 at a time), targets of Vendor/Whole/Dec24/PackingJoins the
#   pool "k" (2 at a time), targets of Vendor/Whole/Dec24/FourRows the pool "r" (1 at a time), targets of
#   Vendor/Whole/Dec24/SpectralShtuka the pool "s" (1 at a time), targets of Vendor/Whole/Dec24/WittRoots the pool "x"
#   (2 at a time), targets of Vendor/Whole/Dec14/LeechLattice/SP (the
#   Sphere-Packing port) the pool "v" (3 at a time), targets of Ports/OpenaiErh (modules OAI.*) and of
#   Vendor/Whole/Dec24/DensityFunctional the pool "o" (2 at a time), targets of Vendor/Whole/Dec24/LehmerClasses the pool "l"
#   (1 at a time), targets of Vendor/Whole/Dec25/ToricCode the pool "t" (2 at a time), targets of the stitching folders
#   Vendor/Whole/Dec25/{HurwitzWalk, EichlerNew, SpinCharacters, TwinObjects, YmGapSupplied, RootIILimit, CircleBox,
#   HurwitzGauge, TorusJoins, NoEscape, SymSqEntire, YmChainJoins, WaveDoors, Rank16Joins, InputJoins, LimitsAreArea} and their check
#   files the pool "e" (6 at a time: measured 2026-12-25, three of its compiles leave about 13 GB available; the stitching
#   agents share it, each compile inside scripts/memguard.sh); every other target uses the pool "p"
#   (2 at a time).
#   sh scripts/lean_queue.sh path/to/File.lean   -> lake env lean on the file
#   sh scripts/lean_queue.sh Module.Name         -> lake build of the module
#   BATCH=1 sh scripts/lean_queue.sh M1 M2      -> one lake build of all the modules named (lake starts once; as many Lean
#                                                  processes as modules, so name at most 2), inside scripts/memguard.sh
#                                                  (MEMFLOOR MB free, MEMCAP MB per Lean process; exit 124 when it stops;
#                                                  BATCHLIMIT seconds of compiling, default 3600; the Weil port's rounds
#                                                  pass 21600, Tom 2026-12-28: "Raise the cap")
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
  *Vendor/Whole/Dec25/HurwitzWalk*|*Vendor.Whole.Dec25.HurwitzWalk*|*Vendor/Whole/Dec25/EichlerNew*|*Vendor.Whole.Dec25.EichlerNew*|*Vendor/Whole/Dec25/SpinCharacters*|*Vendor.Whole.Dec25.SpinCharacters*|*Vendor/Whole/Dec25/TwinObjects*|*Vendor.Whole.Dec25.TwinObjects*|*Vendor/Whole/Dec25/RootIILimit*|*Vendor.Whole.Dec25.RootIILimit*|*Vendor/Whole/Dec25/CircleBox*|*Vendor.Whole.Dec25.CircleBox*|*Vendor/Whole/Dec25/HurwitzGauge*|*Vendor.Whole.Dec25.HurwitzGauge*|*Vendor/Whole/Dec25/TorusJoins*|*Vendor.Whole.Dec25.TorusJoins*|*Vendor/Whole/Dec25/NoEscape*|*Vendor.Whole.Dec25.NoEscape*|*Vendor/Whole/Dec25/SymSqEntire*|*Vendor.Whole.Dec25.SymSqEntire*|*Vendor/Whole/Dec25/YmChainJoins*|*Vendor.Whole.Dec25.YmChainJoins*|*Vendor/Whole/Dec25/WaveDoors*|*Vendor.Whole.Dec25.WaveDoors*|*Vendor/Whole/Dec25/Rank16Joins*|*Vendor.Whole.Dec25.Rank16Joins*|*Vendor/Whole/Dec25/InputJoins*|*Vendor.Whole.Dec25.InputJoins*|*Vendor/Whole/Dec25/LimitsAreArea*|*Vendor.Whole.Dec25.LimitsAreArea*|*Vendor/Whole/Dec25/YmGapSupplied*|*Vendor.Whole.Dec25.YmGapSupplied*|*/scratchpad/stitch/*) POOL=e; SLOTS=${SLOTS:-6} ;;
  *Vendor/Whole/Dec30/FreeString*|*Vendor.Whole.Dec30.FreeString*|*Vendor/Whole/Dec30/EinsteinLimit*|*Vendor.Whole.Dec30.EinsteinLimit*) POOL=fs; SLOTS=${SLOTS:-3} ;;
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
# No wait for free memory here (Tom, 2026-12-25: "you're never going to have it"): a job that has its slot starts at once;
# scripts/memguard.sh around the call stops a compile only when the machine is about to run out.
status=0
if [ -n "$BATCH" ]; then
  sh scripts/memguard.sh "${MEMFLOOR:-1500}" 0 "${BATCHLIMIT:-3600}" lake build "$@"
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
