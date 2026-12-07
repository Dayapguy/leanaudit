#!/usr/bin/env bash
# 4-core / 16 GB Codespace for the speed / noise round. Everything heavy lives on /tmp
# (a real disk): the /workspaces disk is a loop-mounted image, which double-caches Mathlib.
#   /tmp/fc    formal-conjectures 9097e2f (Lean 4.33.1): only its Mathlib cache, no library build
#   /tmp/oma   Left to Solve statements (sparse checkout)
#   ~/tc433    empty core-only project on 4.33.1 (self-test)
set -u
mkdir -p /tmp/elan /tmp/cache
[ -e ~/.elan ] || ln -s /tmp/elan ~/.elan
[ -L ~/.cache ] || { rm -rf ~/.cache; ln -s /tmp/cache ~/.cache; }
export PATH=$HOME/.elan/bin:$PATH
[ -x ~/.elan/bin/elan ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none > /dev/null
cd /tmp
if [ ! -d fc ]; then
  git init -q fc && cd fc && git remote add origin https://github.com/google-deepmind/formal-conjectures
  git fetch -q --depth 1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53 && git checkout -q FETCH_HEAD && cd ..
fi
echo "== fc $(date +%T)" >> ~/setup.log
(cd fc && lake exe cache get > /tmp/fc_cache.log 2>&1)
echo "== fc cache $(date +%T)" >> ~/setup.log
[ -d oma ] || git clone -q --depth 1 --filter=blob:none --sparse https://github.com/lefttosolve2/open-math-agents oma
(cd oma && git sparse-checkout set --no-cone "/statements/*" "/proofs/*" "/content/open_review.json" > /dev/null 2>&1)
mkdir -p ~/tc433 && cd ~/tc433 && echo "leanprover/lean4:v4.33.1" > lean-toolchain \
  && printf 'name = "tc"\n' > lakefile.toml && lake --version > /dev/null 2>&1
elan toolchain install leanprover/lean4:v4.36.0 > /dev/null 2>&1
echo "== done $(date +%T)" >> ~/setup.log; df -h / /tmp >> ~/setup.log
touch ~/setup.done
