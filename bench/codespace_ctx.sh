#!/usr/bin/env bash
# In-context misformal-bench run on a fresh Linux machine (used on a 4-core GitHub Codespace).
#
#   copy this `leanaudit/` folder to ~/leanaudit, then:  bash ~/leanaudit/bench/codespace_ctx.sh > ~/ctx.log 2>&1
#
# For each repository: fetch its Mathlib cache, build the modules the rows' files import,
# run the self-test in that toolchain (skip the repository if it fails), then audit every
# row's old, fixed and current (HEAD) statement inside its file. Writes bench/ctx_<source>.jsonl.
# Repositories are processed one at a time and their .lake deleted after, because each
# Mathlib build takes ~6 GB and a Codespace has 32 GB.
set -u
export PATH=$HOME/.elan/bin:$PATH
LA=~/leanaudit
[ -x ~/.elan/bin/elan ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none > /dev/null
mkdir -p ~/repos && cd ~/repos
[ -d compfiles ] || git clone -q --depth 1 https://github.com/dwrensha/compfiles
[ -d PutnamBench ] || git clone -q --depth 1 https://github.com/trishullab/PutnamBench
[ -d formal-conjectures ] || git clone -q --depth 1 https://github.com/google-deepmind/formal-conjectures
for r in compfiles PutnamBench formal-conjectures; do
  echo "HEAD $r $(git -C $r rev-parse --short HEAD) $(git -C $r log -1 --format=%cs)"
done

run_repo () {
  local name=$1 src=$2 proj=$3 repo=$4 build=$5
  echo "===== $name $(date +%T)"
  (cd $proj && lake exe cache get > /dev/null 2>&1); rm -rf ~/.cache/mathlib
  [ -n "$build" ] && (cd $proj && lake build $build 2>&1 | tail -2)
  echo "-- selftest $(date +%T)"
  if ! (cd $LA && python3 -X utf8 selftest.py $proj Mathlib); then
    echo "SELFTEST FAILED: skipping $name"; rm -rf $proj/.lake; return
  fi
  echo "-- audit $(date +%T)"
  (cd $LA && python3 -X utf8 bench/mfb_context.py bench/data/mfb.jsonl --source $src --repo $repo \
     --project $proj --out bench/ctx_$src.jsonl --probes bench/probes.jsonl --jobs 1 --batch 100)
  echo "== done $name $(date +%T)"; df -h ~ | tail -1
  rm -rf $proj/.lake
}

cd ~/repos/compfiles
mods="ProblemExtraction"
for m in $(cat $LA/bench/mods_compfiles.txt); do [ -f "$(echo $m | tr . /).lean" ] && mods="$mods $m"; done
run_repo compfiles compfiles ~/repos/compfiles ~/repos/compfiles "$mods"
run_repo PutnamBench putnambench ~/repos/PutnamBench/lean4 ~/repos/PutnamBench ""
fc=~/repos/formal-conjectures
fcmods=$(cd $LA && python3 -X utf8 bench/mfb_imports.py bench/data/mfb.jsonl --source formal-conjectures \
         --repo $fc --project $fc --prefix FormalConjectures)
run_repo formal-conjectures formal-conjectures $fc $fc "FormalConjecturesUtil FormalConjecturesForMathlib $fcmods"
touch ~/ctx.done
