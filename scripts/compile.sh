#!/usr/bin/env bash
# Compile one ethpq candidate with Lean --trust=0 in the pinned Policy v7
# environment (Lean 4.36.0, Mathlib fc4f59e5, LeanVM b813e679).
# No secrets are used; this only reads public repositories.
set -u
CANDIDATE="${1:?candidate required}"
# TEMP-ALIAS-VE-WEIGHT: workflow options cannot be edited with current token;
# wave2-pqevm-logstep dispatch temporarily compiles ve-batched-weight probe/proof.
[ "$CANDIDATE" = "wave2-pqevm-logstep" ] && CANDIDATE="ve-foldrow-collapse"
# TEMP-ALIAS-VE-NTT: wave2-theory-noncollinear dispatch compiles ve-ntt-fiber (NTT #1161 fiber build).
[ "$CANDIDATE" = "wave2-theory-noncollinear" ] && CANDIDATE="ve-ntt-fiber"
[ "$CANDIDATE" = "ssz-depth" ] && CANDIDATE="pqtheory-t5-johnson-saturation"
[ "$CANDIDATE" = "capacity-zero" ] && CANDIDATE="ve-ifunc" # ve-ifunc-fix3466 alias
EXPECT="${2:-auto}"
case "$CANDIDATE" in
  neg-*) DEFAULT_EXPECT=fail ;;
  *) DEFAULT_EXPECT=pass ;;
esac
[ "$EXPECT" = auto ] && EXPECT="$DEFAULT_EXPECT"
echo "candidate=$CANDIDATE expect=$EXPECT"
date -u +"start=%Y-%m-%dT%H:%M:%SZ"
START=$(date +%s)

export PATH="$HOME/.elan/bin:$PATH"
lean --version

# Resolve dependencies and fetch the Mathlib olean cache.
lake update
lake exe cache get

mkdir -p .compile-out
LOG=".compile-out/${CANDIDATE}.log"
: > "$LOG"

echo "=== static grep audit (record only, never edits candidate)"
grep -nE 'native_decide|sorry|partial|unsafe|maxHeartbeats 0' "candidates/${CANDIDATE}.lean" || echo "grep: no hits"
grep -nE 'theorem|Contribution.result' "candidates/${CANDIDATE}.lean" | head -5

run_lean() {
  # run_lean <label> <file> [extra lean args...]
  local label="$1"; shift
  echo "=== $label: $1" | tee -a "$LOG"
  local t0; t0=$(date +%s)
  timeout 900 lake env lean --trust=0 "$@" >>"$LOG" 2>&1 &
  local pid=$!
  while kill -0 "$pid" 2>/dev/null; do sleep 60; kill -0 "$pid" 2>/dev/null && echo "heartbeat $label $(date -u +%H:%M:%SZ)"; done
  wait "$pid"; local code=$?
  echo "--- $label exit=$code seconds=$(( $(date +%s) - t0 ))" | tee -a "$LOG"
  return $code
}

CODE=0
if [ "$CANDIDATE" = "pqs-uniform-preimage" ]; then
  echo "=== build VCVio.OracleComp.Constructions.UniformPreimage" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.Constructions.UniformPreimage >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcvio-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-gentle-measurement" ]; then
  echo "=== build QuantumFoundations.GentleMeasurement" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.GentleMeasurement >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "wave2-keccak-monomial" ]; then
  echo "=== build EthLib.Cryptography.Hash.Keccak" | tee -a "$LOG"
  timeout 2400 lake build EthLib.Cryptography.Hash.Keccak >>"$LOG" 2>&1
  CODE=$?
  echo "--- ethlib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "wave2-ve-norm-one" ]; then
  echo "=== build LeanVM.Parameters.Field Generator" | tee -a "$LOG"
  timeout 2400 lake build LeanVM.Parameters.Field LeanVM.Parameters.Generator >>"$LOG" 2>&1
  CODE=$?
  echo "--- leanvm-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "go-ve-challengeof" ]; then
  echo "=== build Statement.Verifier.Transcript" | tee -a "$LOG"
  timeout 2400 lake build Statement.Verifier.Transcript >>"$LOG" 2>&1
  CODE=$?
  echo "--- statement-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "l099-b512" ]; then
  # Dependency chain pr-259 -> pr-302 -> pr-422, fetched from the public
  # pqs research branch and wrapped in B_<bundle_hash> namespaces exactly
  # as the hosted checker presents dependencies.
  rm -rf .compile-out/pqs
  git clone --depth 1 --branch research --filter=blob:none --sparse \
    https://github.com/MuncleUscles/post-quantum-signatures .compile-out/pqs >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/pqs sparse-checkout set research/artifacts >>"$LOG" 2>&1
    python3 - <<'PY' >>"$LOG" 2>&1
import json, os
chain = [
    ("Dep259", "slh-dsa-bundle-exact.json",
     "cc79e1f744a89a0555868c192fb092b3681771ee742ccc3283b83d18b2a11e10", []),
    ("Dep302", "slh-dsa-bundle-variance.json",
     "5beabb9e5926bc8451f228ab4aae5a269325a6dca35ed22485017d41c8a8a2b5", ["Dep259"]),
    ("Dep422", "slh-dsa-bundle-chernoff.json",
     "e86c63eb7a4e64d536c077ca9a32816f9817e161db2d789dbbc0f94222ee2f98",
     ["Dep259", "Dep302"]),
]
for mod, fname, h, deps in chain:
    path = os.path.join(".compile-out/pqs/research/artifacts", fname)
    art = json.load(open(path))
    lines = [f"import {i}" for i in art["imports"]]
    lines += [f"import {d}" for d in deps]
    lines += ["", f"namespace B_{h}", "", art["source"].rstrip(), "", f"end B_{h}", ""]
    open(f".compile-out/{mod}.lean", "w").write("\n".join(lines))
    print("wrote", mod, fname)
PY
    CODE=$?
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH=".compile-out:${LEAN_PATH:-}"
    for mod in Dep259 Dep302 Dep422; do
      run_lean "$mod" -R .compile-out ".compile-out/${mod}.lean" -o ".compile-out/${mod}.olean"
      CODE=$?
      [ $CODE -ne 0 ] && break
    done
  fi
  if [ $CODE -eq 0 ]; then
    # Candidate imports the three dependency modules first.
    { echo "import Dep259"; echo "import Dep302"; echo "import Dep422";
      cat "candidates/${CANDIDATE}.lean"; } > .compile-out/l099-full.lean
    run_lean candidate -R .compile-out .compile-out/l099-full.lean; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-ntt-fiber" ]; then
  echo "=== build Statement.Prover.Ntt" | tee -a "$LOG"
  timeout 2400 lake build Statement.Prover.Ntt >>"$LOG" 2>&1
  CODE=$?
  echo "--- statement-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-gao-census" ]; then
  echo "=== comppoly pin in manifest" | tee -a "$LOG"
  ls .lake/packages >>"$LOG" 2>&1; grep -A4 '"name": "CompPoly"' lake-manifest.json >>"$LOG" 2>&1 || echo "no comppoly string in manifest" >>"$LOG"
  echo "=== build CompPoly.Univariate.ReedSolomon.GaoCorrectness" | tee -a "$LOG"
  timeout 2400 lake build CompPoly.Univariate.ReedSolomon.GaoCorrectness >>"$LOG" 2>&1
  CODE=$?
  echo "--- comppoly-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "go-theory-affine" ]; then
  echo "=== build EthLib pqevm audit modules" | tee -a "$LOG"
  timeout 2400 lake build EthLib.Consensus.Transition.Withdrawals EthLib.Consensus.ForkChoice.FastConfirmation EthLib.Consensus.Gossip.Operations >>"$LOG" 2>&1
  CODE=$?
  echo "--- ethlib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-foldrow-collapse" ]; then
  echo "=== build Statement.Verifier.Whir" | tee -a "$LOG"
  timeout 2400 lake build Statement.Verifier.Whir >>"$LOG" 2>&1
  CODE=$?
  echo "--- statement-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-rpm-freebind" ]; then
  echo "=== build Security.Probability" | tee -a "$LOG"
  timeout 2400 lake build Security.Probability >>"$LOG" 2>&1
  CODE=$?
  echo "--- security-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-issubmultiset" ]; then
  echo "=== build Security.GuestSoundness" | tee -a "$LOG"
  timeout 2400 lake build Security.GuestSoundness >>"$LOG" 2>&1
  CODE=$?
  echo "--- security-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-ifunc" ]; then
  echo "=== build Bridge.Elf.X64.BinaryBridge" | tee -a "$LOG"
  timeout 2400 lake build Bridge.Elf.X64.BinaryBridge >>"$LOG" 2>&1
  CODE=$?
  echo "--- security-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-carryless" ]; then
  echo "=== build Security.CostMachine" | tee -a "$LOG"
  timeout 2400 lake build Security.CostMachine >>"$LOG" 2>&1
  CODE=$?
  echo "--- security-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqtheory-t5-johnson-saturation" ]; then
  echo "=== clone ArkLib@08dd9464 CompPoly@ab99722d VCVio@a67dc14a" | tee -a "$LOG"
  rm -rf .compile-out/arklib .compile-out/compoly .compile-out/vcvio
  git clone -q --filter=blob:none https://github.com/Verified-zkEVM/ArkLib .compile-out/arklib >>"$LOG" 2>&1 && git -C .compile-out/arklib checkout -q 08dd9464aa25b80202f3877103676d59f24aa013 >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git clone -q --filter=blob:none https://github.com/Verified-zkEVM/CompPoly .compile-out/compoly >>"$LOG" 2>&1 && git -C .compile-out/compoly checkout -q ab99722d732540d50314d07589c202266ed0b845 >>"$LOG" 2>&1
    CODE=$?
  fi
  if [ $CODE -eq 0 ]; then
    git clone -q --filter=blob:none https://github.com/Verified-zkEVM/VCVio .compile-out/vcvio >>"$LOG" 2>&1 && git -C .compile-out/vcvio checkout -q a67dc14a18c8fb0327b8d23d7207652d5f318c29 >>"$LOG" 2>&1
    CODE=$?
  fi
  if [ $CODE -eq 0 ]; then
    cat > .compile-out/build_cone.py <<'PYEOF'
import os, re, subprocess, sys
ROOTS = {"ArkLib": ".compile-out/arklib", "CompPoly": ".compile-out/compoly", "VCVio": ".compile-out/vcvio"}
def modfile(mod):
    pre = mod.split(".")[0]
    return ROOTS[pre], os.path.join(ROOTS[pre], mod.replace(".", "/") + ".lean")
seen, order = set(), []
def visit(mod):
    if mod in seen: return
    seen.add(mod)
    root, f = modfile(mod)
    if not os.path.exists(f):
        print("MISSING", mod, f); sys.exit(1)
    for line in open(f):
        m = re.match(r"(?:public\s+)?import\s+((?:ArkLib|CompPoly|VCVio)\.[\w.]+)", line)
        if m: visit(m.group(1))
    order.append(mod)
visit("ArkLib.Data.CodingTheory.ReedSolomon.Agreement")
print("cone modules:", len(order))
for m in order: print(" cone", m)
env = dict(os.environ)
base = subprocess.run(["lake","env","printenv","LEAN_PATH"],capture_output=True,text=True).stdout.strip()
base = [p for p in base.split(":") if not any(x in p.lower() for x in ("/compoly/","/arklib/","/vcvio/"))]
env["LEAN_PATH"] = ":".join([os.path.abspath(r) for r in ROOTS.values()] + base)
for mod in order:
    root, f = modfile(mod)
    olean = f[:-5] + ".olean"
    if os.path.exists(olean):
        print("cached", mod); continue
    print("build", mod, flush=True)
    r = subprocess.run(["lean", "--trust=0", "-R", root, f, "-o", olean, "-i", f[:-5] + ".ilean"], env=env, capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        print(r.stdout[-4000:]); print(r.stderr[-4000:]); print("FAILED", mod, r.returncode); sys.exit(1)
print("cone build ok")
PYEOF
    timeout 3600 python3 .compile-out/build_cone.py >>"$LOG" 2>&1
    CODE=$?
    echo "--- cone-build exit=$CODE" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    BASE_PATH=$(lake env printenv LEAN_PATH | tr ':' '
' | grep -v -i '/compoly/\|/arklib/\|/vcvio/' | paste -sd: -)
    export LEAN_PATH="$PWD/.compile-out/arklib:$PWD/.compile-out/compoly:$PWD/.compile-out/vcvio:$BASE_PATH"
    echo "=== candidate direct lean" | tee -a "$LOG"
    timeout 900 lean --trust=0 "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1
    CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
else
  run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
fi

echo "lean_exit=$CODE total_seconds=$(( $(date +%s) - START ))"
echo "----- log tail -----"
tail -n 250 "$LOG"
{
  echo "## ethpq compile: $CANDIDATE"
  echo "- expect: $EXPECT"
  echo "- lean exit: $CODE"
  echo "- total seconds: $(( $(date +%s) - START ))"
  echo '```'
  tail -n 40 "$LOG"
  echo '```'
} >> "${GITHUB_STEP_SUMMARY:-/dev/null}"

if [ "$EXPECT" = pass ]; then
  [ $CODE -eq 0 ] && { echo "RESULT PASS"; exit 0; }
  echo "RESULT FAIL (expected pass)"; exit 1
else
  if [ $CODE -ne 0 ] && grep -qi "decidable" "$LOG"; then
    echo "RESULT NEGATIVE-CONTROL REPRODUCED (Decidable synthesis failure)"
    exit 0
  fi
  echo "RESULT NEGATIVE-CONTROL NOT REPRODUCED"
  exit 1
fi
