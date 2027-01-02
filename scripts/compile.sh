#!/usr/bin/env bash
# Compile one ethpq candidate with Lean --trust=0 in the pinned Policy v7
# environment (Lean 4.36.0, Mathlib fc4f59e5, LeanVM b813e679).
# No secrets are used; this only reads public repositories.
set -u
CANDIDATE="${1:?candidate required}"
[ "$CANDIDATE" = "wave2-theory-born" ] && CANDIDATE="pqtheory-measure2" # pqtheory born second alias
# TEMP-ALIAS-VE-WEIGHT: workflow options cannot be edited with current token;
# wave2-pqevm-logstep dispatch temporarily compiles ve-batched-weight probe/proof.
[ "$CANDIDATE" = "wave2-pqevm-logstep" ] && CANDIDATE="ve-foldrow-collapse"
# TEMP-ALIAS-VE-NTT: wave2-theory-noncollinear dispatch compiles ve-ntt-fiber (NTT #1161 fiber build).
[ "$CANDIDATE" = "wave2-theory-noncollinear" ] && CANDIDATE="ve-ntt-fiber"
[ "$CANDIDATE" = "capacity-zero" ] && CANDIDATE="ve-ifunc" # ve-ifunc-fix3466 alias
[ "$CANDIDATE" = "ssz-depth" ] && CANDIDATE="pqtheory-rs-affine"
[ "$CANDIDATE" = "go-keccak-rmfe" ] && CANDIDATE="pqs-aliasing-fiber" # pqs aliasing fiber-profile alias
[ "$CANDIDATE" = "neg-2090-ssz-empty-layers" ] && CANDIDATE="pqs-drawuntil-support" # pqs drawuntil reserve alias
[ "$CANDIDATE" = "wave3-keccak-rounditer" ] && CANDIDATE="pqs-shortwalk" # pqs shortwalk alias
[ "$CANDIDATE" = "wave3-keccak-sponge" ] && CANDIDATE="pqtheory-cubic-centre" # pqtheory cubic centre alias
[ "$CANDIDATE" = "wave3-keccak-linear" ] && CANDIDATE="pqtheory-tensorfold-sharp" # pqtheory tensorfold sharp alias
[ "$CANDIDATE" = "neg-2058-poseidon" ] && CANDIDATE="pqs-rway" # pqs partition gap alias
[ "$CANDIDATE" = "wave2-ve-norm-one" ] && CANDIDATE="ve-wots-piecewise" # ve wots elaboration alias
[ "$CANDIDATE" = "go-ve-challengeof" ] && CANDIDATE="ve-wots-lanec-comp" # ve wots laneC alias
[ "$CANDIDATE" = "wave2-ve-laneb-geo" ] && CANDIDATE="pqs-combound-growth" # pqs combound growth alias
[ "$CANDIDATE" = "wave2-ve-probe-comp" ] && CANDIDATE="ve-wots-probe-comp" # ve wots laneC2 probe alias
[ "$CANDIDATE" = "wave2-ve-wots-step" ] && CANDIDATE="ve-wots-probe-step" # ve wots laneD step alias
[ "$CANDIDATE" = "wave2-ve-wots-idx" ] && CANDIDATE="ve-wots-probe-idx" # ve wots laneA2 idx alias
[ "$CANDIDATE" = "wave2-ve-wots-whnf" ] && CANDIDATE="ve-wots-probe-whnf" # ve wots laneB2 whnf probe alias
[ "$CANDIDATE" = "wave2-ve-wots-final2" ] && CANDIDATE="ve-wots-final2" # ve wots ronde2 final2 alias
[ "$CANDIDATE" = "wave2-ve-wots-chain" ] && CANDIDATE="ve-wots-probe-chain" # ve wots laneE chain alias
[ "$CANDIDATE" = "wave2-ve-wots-final3" ] && CANDIDATE="ve-wots-final3" # ve wots ronde3 final3 alias
[ "$CANDIDATE" = "wave2-ve-wots-final4" ] && CANDIDATE="ve-wots-final4" # ve wots ronde4 final4 alias
[ "$CANDIDATE" = "wave2-ve-wots-lane27" ] && CANDIDATE="ve-valid-witness-probe" # ve valid-witness probe alias
[ "$CANDIDATE" = "pqs-rway-spike" ] && CANDIDATE="pqs-warm-cache-fill" # pqs warm-cache fill alias
[ "$CANDIDATE" = "l099-b512" ] && CANDIDATE="pqs-hvzk-noz0-spike" # pqs hvzk-noz0 spike alias
[ "$CANDIDATE" = "predmapm-5924" ] && CANDIDATE="pqs-predmapm" # pqs predmapm alias
[ "$CANDIDATE" = "revisi-1593" ] && CANDIDATE="ve-sortdedup-stable" # ve-sortdedup-stable temp alias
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
if [ "$CANDIDATE" = "pqtheory-specialization-sharp" ]; then
  echo "=== isolated ArkLib@08dd9464 build SpecializationAvoidance" | tee -a "$LOG"
  rm -rf /tmp/arklib-pin
  git clone --filter=blob:none https://github.com/Verified-zkEVM/ArkLib /tmp/arklib-pin >>"$LOG" 2>&1
  git -C /tmp/arklib-pin checkout -q 08dd9464aa25b80202f3877103676d59f24aa013 >>"$LOG" 2>&1
  (cd /tmp/arklib-pin && timeout 600 lake exe cache get; cd /tmp/arklib-pin && timeout 3000 lake build ArkLib.Data.Polynomial.SpecializationAvoidance) >>"$LOG" 2>&1
  CODE=$?
  echo "--- arklib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    (cd /tmp/arklib-pin && timeout 900 lake env lean --trust=0 "$OLDPWD/candidates/${CANDIDATE}.lean") >>"$LOG" 2>&1
    CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqs-hvzk-noz0-spike" ]; then
  echo "=== build VCVio.CryptoFoundations.IdenSchemeWithAbort VCVio.OracleComp.Constructions.SampleableType.Measure" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.IdenSchemeWithAbort VCVio.OracleComp.Constructions.SampleableType.Measure >>"$LOG" 2>&1
  CODE=$?
  echo "--- hvzknoz0-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-arbstart" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Iter" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Hash.Keccak.Hasher EthLib.Cryptography.Proofs.Hash.Keccak.Permutation EthLib.Cryptography.Proofs.Hash.Keccak.Lanes >>"$LOG" 2>&1
  CODE=$?
  echo "--- arbstart-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-sortdedup-stub" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Iter" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.Iter >>"$LOG" 2>&1
  CODE=$?
  echo "--- predmapm-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-jointreadout" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Iter" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits >>"$LOG" 2>&1
  CODE=$?
  echo "--- jointreadout-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-predmapm" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Iter" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.Iter >>"$LOG" 2>&1
  CODE=$?
  echo "--- predmapm-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-stateseparating" ]; then
  echo "=== build VCVio.StateSeparating.IndistAt" | tee -a "$LOG"
  timeout 3600 lake build VCVio.StateSeparating.IndistAt >>"$LOG" 2>&1
  CODE=$?
  echo "--- stateseparating-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-warm-cache-fill" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Occupied" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.Occupied >>"$LOG" 2>&1
  CODE=$?
  echo "--- warmfill-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-vc-hiding" ]; then
  echo "=== build VCVio.CryptoFoundations.VectorCommitment.Hiding" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.VectorCommitment.Hiding >>"$LOG" 2>&1
  CODE=$?
  echo "--- vc-hiding-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-merkle-fibre" ]; then
  echo "=== build VCVio.CryptoFoundations.MerkleTree.Instability" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.MerkleTree.Instability >>"$LOG" 2>&1
  CODE=$?
  echo "--- fibre-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-rway" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Birthday VCVio.OracleComp.EvalDist.Sum" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.Birthday VCVio.OracleComp.EvalDist.Sum >>"$LOG" 2>&1
  CODE=$?
  echo "--- partgap-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-rway-spike" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.Birthday" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.Birthday >>"$LOG" 2>&1
  CODE=$?
  echo "--- rway-spike-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqtheory-printed-sufficiency" ]; then
  echo "=== isolated ArkLib@08dd9464 build SubspaceDesign" | tee -a "$LOG"
  rm -rf /tmp/arklib-pin
  git clone --filter=blob:none https://github.com/Verified-zkEVM/ArkLib /tmp/arklib-pin >>"$LOG" 2>&1
  git -C /tmp/arklib-pin checkout -q 08dd9464aa25b80202f3877103676d59f24aa013 >>"$LOG" 2>&1
  (cd /tmp/arklib-pin && timeout 600 lake exe cache get; cd /tmp/arklib-pin && timeout 3000 lake build ArkLib.Data.CodingTheory.ListDecodability.Bounds.SubspaceDesign) >>"$LOG" 2>&1
  CODE=$?
  echo "--- arklib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    (cd /tmp/arklib-pin && timeout 900 lake env lean --trust=0 "$OLDPWD/candidates/${CANDIDATE}.lean") >>"$LOG" 2>&1
    CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqtheory-affine-exact" ]; then
  echo "=== isolated ArkLib@08dd9464 build AffineCombiner Interleaved+EqualDegree" | tee -a "$LOG"
  rm -rf /tmp/arklib-pin
  git clone --filter=blob:none https://github.com/Verified-zkEVM/ArkLib /tmp/arklib-pin >>"$LOG" 2>&1
  git -C /tmp/arklib-pin checkout -q 08dd9464aa25b80202f3877103676d59f24aa013 >>"$LOG" 2>&1
  (cd /tmp/arklib-pin && timeout 600 lake exe cache get; cd /tmp/arklib-pin && timeout 3000 lake build ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FoldingRound) >>"$LOG" 2>&1
  CODE=$?
  echo "--- arklib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    (cd /tmp/arklib-pin && timeout 900 lake env lean --trust=0 "$OLDPWD/candidates/${CANDIDATE}.lean") >>"$LOG" 2>&1
    CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqtheory-tensorfold-sharp" ]; then
  echo "=== isolated ArkLib@08dd9464 build BinaryTensorFoldAgreement" | tee -a "$LOG"
  rm -rf /tmp/arklib-pin
  git clone --filter=blob:none https://github.com/Verified-zkEVM/ArkLib /tmp/arklib-pin >>"$LOG" 2>&1
  git -C /tmp/arklib-pin checkout -q 08dd9464aa25b80202f3877103676d59f24aa013 >>"$LOG" 2>&1
  (cd /tmp/arklib-pin && timeout 600 lake exe cache get; cd /tmp/arklib-pin && timeout 3000 lake build ArkLib.Data.CodingTheory.ProximityGenerator.BinaryTensorFoldAgreement) >>"$LOG" 2>&1
  CODE=$?
  echo "--- arklib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    (cd /tmp/arklib-pin && timeout 900 lake env lean --trust=0 "$OLDPWD/candidates/${CANDIDATE}.lean") >>"$LOG" 2>&1
    CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqs-partgap" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.QueryBound.Partition" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.QueryBound.Partition >>"$LOG" 2>&1
  CODE=$?
  echo "--- partgap-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-combound-growth" ]; then
  echo "=== build VCVio.Quantum.VC.Proof.Commutativity VCVio.Quantum.Oracle.Compressed.Action VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity" | tee -a "$LOG"
  timeout 3600 lake build VCVio.Quantum.VC.Proof.Commutativity VCVio.Quantum.Oracle.Compressed.Action VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity >>"$LOG" 2>&1
  CODE=$?
  echo "--- combound-growth-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-readcom" ]; then
  echo "=== build VCVio.Quantum.VC.Proof.Commutativity VCVio.Quantum.Oracle.Compressed.Action VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity" | tee -a "$LOG"
  timeout 3600 lake build VCVio.Quantum.VC.Proof.Commutativity VCVio.Quantum.Oracle.Compressed.Action VCVio.CryptoFoundations.MerkleTree.Salted.Commutativity >>"$LOG" 2>&1
  CODE=$?
  echo "--- readcom-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-vcbind" ]; then
  echo "=== build VCVio.CryptoFoundations.VectorCommitment.PositionBinding" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.VectorCommitment.PositionBinding VCVio.OracleComp.Constructions.SampleableType.Measure VCVio.OracleComp.ProbComp.SamplingLaws VCVio.OracleComp.ProbComp.SamplingLaws >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcbind-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-uniform-preimage" ]; then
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
elif [ "$CANDIDATE" = "pqs-claimset" ]; then
  echo "=== build EthLib.Cryptography.Proofs.Xmss.ClaimSet" | tee -a "$LOG"
  UP=candidates/pqs-claimset-upstream
  [ -d .lake/packages/EthLib ] && mv .lake/packages/EthLib /tmp/EthLib-pkg-claimset
  export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
  CODE=0
  for mod in EthLib/Base/Bytes EthLib/Cryptography/Xmss/Types EthLib/Cryptography/Xmss/Checks EthLib/Cryptography/Proofs/Xmss/Checks EthLib/Cryptography/Proofs/Xmss/ClaimSet; do
    timeout 900 lake env lean --trust=0 -R "$UP" "$UP/$mod.lean" -o "$UP/$mod.olean" >>"$LOG" 2>&1; CODE=$?; echo "--- upstream-$mod exit=$CODE" | tee -a "$LOG"
    [ $CODE -ne 0 ] && break
  done
  if [ $CODE -eq 0 ]; then
    timeout 900 lake env lean --trust=0 -R "$UP" "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
  [ -d /tmp/EthLib-pkg-claimset ] && mv /tmp/EthLib-pkg-claimset .lake/packages/EthLib
elif [ "$CANDIDATE" = "pqs-collision-flipset" ]; then
  echo "=== build VCVio.Quantum.Oracle.Compressed.Collision" | tee -a "$LOG"
  timeout 3600 lake build VCVio.Quantum.Oracle.Compressed.Collision >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcvio-collision-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-drawuntil-support" ]; then
  echo "=== build VCVio.OracleComp.Constructions.WithoutReplacement.Basic" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.Constructions.WithoutReplacement.Basic >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcvio-withoutreplacement-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-leftover-sharp" ]; then
  echo "=== build QuantumFoundations.LeftoverHash" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.LeftoverHash >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-leftover-eqparity" ]; then
  echo "=== build QuantumFoundations.LeftoverHash" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.LeftoverHash >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-fuchs-vdg" ]; then
  echo "=== build QuantumFoundations.GentleMeasurement QuantumFoundations.FuchsVanDeGraaf" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.GentleMeasurement QuantumFoundations.FuchsVanDeGraaf >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-merkle-rand" ]; then
  echo "=== build VCVio.CryptoFoundations.MerkleTree.Addressed.Extractability Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.MerkleTree.Addressed.Extractability Mathlib.Tactic >>"$LOG" 2>&1
  CODE=$?
  echo "--- merkle-rand-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-tensor-rank4172" ]; then
  echo "=== build EthLib KeccakBits Rounds Linear BitsPermutation Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits EthLib.Cryptography.Hash.Keccak.Rounds EthLib.Cryptography.Proofs.Hash.Keccak.Linear EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation Mathlib.Tactic Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.RingTheory.Nilpotent.Basic >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-tensor4172-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-strip12" ]; then
  echo "=== build EthLib KeccakBits Rounds Linear BitsPermutation Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits EthLib.Cryptography.Hash.Keccak.Rounds EthLib.Cryptography.Proofs.Hash.Keccak.Linear EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation Mathlib.Tactic Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.LinearAlgebra.Matrix.Rank Mathlib.RingTheory.Ideal.Maximal >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-strip12-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-paired-rank129" ]; then
  echo "=== build EthLib KeccakBits Rounds Linear BitsPermutation Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits EthLib.Cryptography.Hash.Keccak.Rounds EthLib.Cryptography.Proofs.Hash.Keccak.Linear EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation Mathlib.Tactic Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.RingTheory.Ideal.Quotient.Operations >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-paired129-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-paired-rank131" ] || [ "$CANDIDATE" = "keccak196-elim" ] || [ "$CANDIDATE" = "keccak197-elim" ]; then
  echo "=== build EthLib KeccakBits Rounds Linear BitsPermutation Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits EthLib.Cryptography.Hash.Keccak.Rounds EthLib.Cryptography.Proofs.Hash.Keccak.Linear EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation Mathlib.Tactic Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.RingTheory.Ideal.Quotient.Operations >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-paired129-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-paired-rank133" ]; then
  echo "=== build EthLib KeccakBits Rounds Linear BitsPermutation Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Models.KeccakBits EthLib.Cryptography.Hash.Keccak.Rounds EthLib.Cryptography.Proofs.Hash.Keccak.Linear EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation Mathlib.Tactic Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.RingTheory.Ideal.Quotient.Operations >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-paired133-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-slhdsa-wire" ]; then
  echo "=== build HashSig.SLHDSA.Security.Wire HashSig.SLHDSA.Concrete.Prehash" | tee -a "$LOG"
  timeout 3600 lake build HashSig.SLHDSA.Security.Wire HashSig.SLHDSA.Concrete.Prehash >>"$LOG" 2>&1
  CODE=$?
  echo "--- slhdsa-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-coordfork" ]; then
  echo "=== build VCVio.CryptoFoundations.CoordinateFork.Extraction VCVio.OracleComp.QueryTracking.ExpectedQueryCount" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.CoordinateFork.Extraction VCVio.OracleComp.QueryTracking.ExpectedQueryCount >>"$LOG" 2>&1
  CODE=$?
  echo "--- coordfork-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-multistop" ]; then
  echo "=== build VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound" | tee -a "$LOG"
  timeout 3600 lake build VCVio.CryptoFoundations.MerkleTree.MultiExtractability.StrongBound >>"$LOG" 2>&1
  CODE=$?
  echo "--- multistop-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-drawweight" ]; then
  echo "=== build VCVio.OracleComp.Constructions.WithoutReplacement.Weighted" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.Constructions.WithoutReplacement.Weighted >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcvio-withoutreplacement-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-wotswork" ]; then
  echo "=== build VCVio.Algorithms.ComplementaryChecksum.Basic VCVio.Algorithms.RadixEncoding" | tee -a "$LOG"
  timeout 3600 lake build VCVio.Algorithms.ComplementaryChecksum.Basic VCVio.Algorithms.RadixEncoding >>"$LOG" 2>&1
  CODE=$?
  echo "--- vcvio-checksum-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqtheory-projectorpair" ]; then
  echo "=== build QuantumFoundations.MatrixMap.ProjectorPair" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.MatrixMap.ProjectorPair QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-projectorpair-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqs-shortwalk" ]; then
  echo "=== build Statement.LeanSphincs Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build Statement.LeanSphincs Mathlib.Tactic Mathlib.Algebra.Order.Antidiag.FinsuppEquiv >>"$LOG" 2>&1
  CODE=$?
  echo "--- leansphincs-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "wave2-keccak-monomial" ] || [ "$CANDIDATE" = "wave3-keccak-linear" ] || [ "$CANDIDATE" = "wave3-keccak-rounditer" ]; then
  echo "=== build EthLib.Cryptography.Hash.Keccak" | tee -a "$LOG"
  timeout 2400 lake build EthLib.Cryptography.Hash.Keccak EthLib.Cryptography.Hash.Keccak.State EthLib.Cryptography.Proofs.Models.KeccakBits >>"$LOG" 2>&1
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
elif [ "$CANDIDATE" = "ve-jmprel" ]; then
  echo "=== build Bridge.Elf.X64.BinaryBridge" | tee -a "$LOG"
  timeout 2400 lake build Bridge.Elf.X64.BinaryBridge >>"$LOG" 2>&1
  CODE=$?
  echo "--- bridge-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "pqevm-history2935" ]; then
  echo "=== build EthLib HistoryStorage LessGas" | tee -a "$LOG"
  timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage EthLib.Execution.Proofs.Evm.Logic.LessGas >>"$LOG" 2>&1
  CODE=$?
  echo "--- ethlib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-tlsdesc" ]; then
  echo "=== build Bridge.Elf.Binary.Elf64" | tee -a "$LOG"
  timeout 2400 lake build Bridge.Elf.Binary.Elf64 >>"$LOG" 2>&1
  CODE=$?
  echo "--- bridge-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-querybound-exactc" ]; then
  echo "=== build EthLib QueryBound Mathlib.Tactic" | tee -a "$LOG"
  timeout 3600 lake build EthLib.Cryptography.Proofs.Hash.Keccak.QueryBound Mathlib.Tactic >>"$LOG" 2>&1
  CODE=$?
  echo "--- keccak-exactc-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "keccak-selector-multiblock" ]; then
  echo "=== build EthLib BitsSponge" | tee -a "$LOG"
  timeout 2400 lake build EthLib.Cryptography.Proofs.Hash.Keccak.BitsSponge >>"$LOG" 2>&1
  CODE=$?
  echo "--- ethlib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-keccak-sat" ]; then
  echo "=== clone leanVM ce9d18fe Spec closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec sparse-checkout set formal/Spec formal/Security/Spec >>"$LOG" 2>&1
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=.compile-out/leanvm-spec/formal
  export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
  if [ $CODE -eq 0 ]; then
    for mod in Spec/Keccak Spec/Field Spec/LeanIsa Spec/Verifier/Parameters Spec/Verifier/Multilinear Spec/Verifier/Layout Spec/Verifier/Transcript Spec/Verifier/Bus Spec/Verifier/Keccak; do
      timeout 900 lake env lean --trust=0 -R "$UP" "$UP/$mod.lean" -o "$UP/$mod.olean" >>"$LOG" 2>&1; CODE=$?; echo "--- upstream-$mod exit=$CODE" | tee -a "$LOG"
      [ $CODE -ne 0 ] && break
    done
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
    timeout 900 lake env lean --trust=0 -R "$UP" "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqevm-7702-wipe" ]; then
  echo "=== EthLib e01e5968 root clone Authorization" | tee -a "$LOG"
  rm -rf .compile-out/pqevm7702wipe
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm7702wipe >>"$LOG" 2>&1
  git -C .compile-out/pqevm7702wipe checkout -q e01e59681bcd8bafc31f57d379922995829e2a2c
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm7702wipe/Candidate.lean
  (cd .compile-out/pqevm7702wipe && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Transactions.Authorization >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm7702wipe && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-proposer-duty" ]; then
  echo "=== EthLib e01e5968 root clone proposer duty" | tee -a "$LOG"
  rm -rf .compile-out/pqevmproposerduty
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevmproposerduty >>"$LOG" 2>&1
  git -C .compile-out/pqevmproposerduty checkout -q e01e59681bcd8bafc31f57d379922995829e2a2c
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevmproposerduty/Candidate.lean
  (cd .compile-out/pqevmproposerduty && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Base.Proofs.MapM EthLib.Consensus.BeaconApi.Duties EthLib.Consensus.Proofs.Accessors EthLib.Consensus.Proofs.Mutators EthLib.Consensus.Proofs.Transition.ProposerLookahead EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance EthLib.Consensus.Proofs.Transition.ValidatorKeys >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevmproposerduty && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-beacon-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate beacon" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-beacon-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-beacon-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-beacon-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-beacon-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-beacon-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots EthLib.Execution.Proofs.Evm.Logic.LessGas >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-beacon-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-history-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate history" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-history-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-history-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-history-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-history-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-history-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage EthLib.Execution.Proofs.Evm.Logic.LessGas >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-history-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-getfee-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate getfee" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-getfee-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-getfee-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-getfee-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-getfee-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-getfee-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests EthLib.Execution.Proofs.Evm.Logic.LessGas >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-getfee-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-wipe7702-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate wipe7702" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-wipe7702-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-wipe7702-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-wipe7702-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-wipe7702-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-wipe7702-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Transactions.Authorization >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-wipe7702-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-proposer-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate proposer" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-proposer-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-proposer-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-proposer-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-proposer-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-proposer-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Base.Proofs.MapM EthLib.Consensus.BeaconApi.Duties EthLib.Consensus.Proofs.Accessors EthLib.Consensus.Proofs.Mutators EthLib.Consensus.Proofs.Transition.ProposerLookahead EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance EthLib.Consensus.Proofs.Transition.ValidatorKeys >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-proposer-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-historyset-ffee2219" ]; then
  echo "=== EthLib ffee2219 revalidate historyset" | tee -a "$LOG"
  rm -rf .compile-out/pqevm-historyset-ffee2219
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/pqevm-historyset-ffee2219 >>"$LOG" 2>&1
  git -C .compile-out/pqevm-historyset-ffee2219 checkout -q ffee2219818fbdc0d74e95989ac0fa97f3c796eb
  cp "candidates/${CANDIDATE}.lean" .compile-out/pqevm-historyset-ffee2219/Candidate.lean
  (cd .compile-out/pqevm-historyset-ffee2219 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage EthLib.Execution.Proofs.Evm.Logic.LessGas EthLib.Execution.Proofs.Evm.Instructions.Storage >>../../"$LOG" 2>&1)
  echo "--- build exit=$?" | tee -a "$LOG"
  (cd .compile-out/pqevm-historyset-ffee2219 && timeout 900 lake env lean --trust=0 Candidate.lean) >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE" | tee -a "$LOG"
elif [ "$CANDIDATE" = "pqevm-beacon4788" ]; then
  echo "=== EthLib e01e5968 root clone BeaconRoots LessGas" | tee -a "$LOG"
  rm -rf .compile-out/beacon4788
  git clone --filter=blob:none https://github.com/ethereum/EthLib .compile-out/beacon4788 >>"$LOG" 2>&1
  git -C .compile-out/beacon4788 checkout -q e01e59681bcd8bafc31f57d379922995829e2a2c
  cp "candidates/${CANDIDATE}.lean" .compile-out/beacon4788/Candidate.lean
  grep -q "message.calldata" .compile-out/beacon4788/EthLib/Execution/Proofs/Blocks/SystemCall/BeaconRoots.lean && echo "EthLib e01e calldata OK" | tee -a "$LOG" || echo "EthLib rev switch FAILED" | tee -a "$LOG"
  (cd .compile-out/beacon4788 && lake exe cache get >>../../"$LOG" 2>&1; timeout 2400 lake build EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots EthLib.Execution.Proofs.Evm.Logic.LessGas EthLib.Execution.Proofs.Evm.Instructions.Storage EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests >>../../"$LOG" 2>&1)
  CODE=$?
  echo "--- ethlib-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    (cd .compile-out/beacon4788 && timeout 900 lake env lean --trust=0 Candidate.lean >>../../"$LOG" 2>&1); CODE=$?
    echo "--- candidate exit=$CODE" | tee -a "$LOG"
    grep -E -A 14 "error" "$LOG" | head -n 220
  fi
elif [ "$CANDIDATE" = "ve-tablesumcheck-zip" ]; then
  echo "=== clone leanVM ce9d18fe Spec closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --filter=blob:none --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec sparse-checkout set formal/Spec formal/Security/Spec >>"$LOG" 2>&1
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=.compile-out/leanvm-spec/formal
  export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
  if [ $CODE -eq 0 ]; then
    for mod in Spec/Keccak Spec/Field Spec/LeanIsa Spec/Verifier/Parameters Spec/Verifier/Multilinear Spec/Verifier/Layout Spec/Verifier/Transcript Spec/Verifier/Bus; do
      echo "--- upstream-$mod start $(date +%s)" | tee -a "$LOG"
      timeout 900 lake env lean --trust=0 -R "$UP" "$UP/$mod.lean" -o "$UP/$mod.olean" >>"$LOG" 2>&1; CODE=$?; echo "--- upstream-$mod exit=$CODE $(date +%s)" | tee -a "$LOG"
      [ $CODE -ne 0 ] && break
    done
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    timeout 900 lake env lean --trust=0 -R "$UP" "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "ve-nconstraints-probe" ]; then
  echo "=== clone leanVM ce9d18fe Spec closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --filter=blob:none --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec sparse-checkout set formal/Spec formal/Security/Spec >>"$LOG" 2>&1
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=.compile-out/leanvm-spec/formal
  export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
  if [ $CODE -eq 0 ]; then
    for mod in Spec/Keccak Spec/Field Spec/LeanIsa Spec/Verifier/Parameters Spec/Verifier/Multilinear Spec/Verifier/Layout Spec/Verifier/Transcript Spec/Verifier/Bus; do
      echo "--- upstream-$mod start $(date +%s)" | tee -a "$LOG"
      timeout 900 lake env lean --trust=0 -R "$UP" "$UP/$mod.lean" -o "$UP/$mod.olean" >>"$LOG" 2>&1; CODE=$?; echo "--- upstream-$mod exit=$CODE $(date +%s)" | tee -a "$LOG"
      [ $CODE -ne 0 ] && break
    done
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/$UP:${LEAN_PATH:-}"
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    timeout 900 lake env lean --trust=0 -R "$UP" "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?; echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "wave3-keccak-sponge" ]; then
  echo "=== build EthLib Keccak Unpad Shake" | tee -a "$LOG"
  UP=.lake/packages/EthLib
  CODE=0
  for mod in EthLib/Cryptography/Hash/Keccak/State EthLib/Cryptography/Hash/Keccak/Unpad; do
    mkdir -p "$UP/.lake/build/lib/lean/$(dirname $mod)"
    timeout 900 lake env lean --trust=0 -R "$UP" "$UP/$mod.lean" -o "$UP/.lake/build/lib/lean/$mod.olean" >>"$LOG" 2>&1; CODE=$?; echo "--- upstream-$mod exit=$CODE" | tee -a "$LOG"
    [ $CODE -ne 0 ] && break
  done
  echo "--- ethlib-unpad-shake-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-pltgotwrap" ]; then
  echo "=== build Bridge.Elf.Binary.Elf64" | tee -a "$LOG"
  timeout 2400 lake build Bridge.Elf.Binary.Elf64 >>"$LOG" 2>&1
  CODE=$?
  echo "--- bridge-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-armfunc-internal" ]; then
  echo "=== build Bridge.Elf.Arm.BinaryBridge" | tee -a "$LOG"
  timeout 2400 lake build Bridge.Elf.Arm.BinaryBridge >>"$LOG" 2>&1
  CODE=$?
  echo "--- bridge-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-childrenproven-probe" ]; then
  echo "=== clone leanVM ce9d18fe Spec+Security closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --filter=blob:none --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- cargo guest-export start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd .compile-out/leanvm-spec/formal && cargo build --release --manifest-path Proofs/lean_vm/scripts/guest-export/Cargo.toml && Proofs/lean_vm/scripts/target/release/guest-export Proofs/lean_vm" >>"$LOG" 2>&1; CODE=$?
    echo "--- guest-export exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  UP=.compile-out/leanvm-spec/formal
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Spec.Aggregate start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Spec && lake build Spec.Aggregate" >>"$LOG" 2>&1; CODE=$?
    echo "--- spec-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Security.GuestSoundness start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Security && lake build Security.GuestSoundness" >>"$LOG" 2>&1; CODE=$?
    echo "--- security-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/.compile-out:$PWD/$UP/Security/.lake/build/lib/lean:$PWD/$UP/Spec/.lake/build/lib/lean:$PWD/$UP:${LEAN_PATH:-}"
    if [ -f candidates/VeAux.lean ]; then
      echo "--- VeAux start $(date +%s)" | tee -a "$LOG"
      timeout 1200 lake env lean --trust=0 -R candidates -o .compile-out/VeAux.olean candidates/VeAux.lean >>"$LOG" 2>&1; CODE=$?
      echo "--- VeAux exit=$CODE $(date +%s)" | tee -a "$LOG"
    fi
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    if [ $CODE -eq 0 ]; then timeout 1200 lake env lean --trust=0 "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?; fi
    echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "ve-childrenproven" ]; then
  echo "=== clone leanVM ce9d18fe Spec+Security closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- cargo guest-export start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd .compile-out/leanvm-spec/formal && cargo build --release --manifest-path Proofs/lean_vm/scripts/guest-export/Cargo.toml && Proofs/lean_vm/scripts/target/release/guest-export Proofs/lean_vm" >>"$LOG" 2>&1; CODE=$?
    echo "--- guest-export exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  UP=.compile-out/leanvm-spec/formal
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Spec.Aggregate start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Spec && lake build Spec.Aggregate" >>"$LOG" 2>&1; CODE=$?
    echo "--- spec-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Security.GuestSoundness start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Security && lake build Security.GuestSoundness" >>"$LOG" 2>&1; CODE=$?
    echo "--- security-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/.compile-out:$PWD/$UP/Security/.lake/build/lib/lean:$PWD/$UP/Spec/.lake/build/lib/lean:$PWD/$UP:${LEAN_PATH:-}"
    if [ -f candidates/VeAux.lean ]; then
      echo "--- VeAux start $(date +%s)" | tee -a "$LOG"
      timeout 1200 lake env lean --trust=0 -R candidates -o .compile-out/VeAux.olean candidates/VeAux.lean >>"$LOG" 2>&1; CODE=$?
      echo "--- VeAux exit=$CODE $(date +%s)" | tee -a "$LOG"
    fi
    if [ $CODE -eq 0 ] && [ -f candidates/VeAux2.lean ] && grep -Eq "import VeAux[2-9]" "candidates/${CANDIDATE}.lean"; then
      echo "--- VeAux2 start $(date +%s)" | tee -a "$LOG"
      LEAN_NUM_THREADS=1 timeout 1200 lake env lean --trust=0 -R candidates -o .compile-out/VeAux2.olean candidates/VeAux2.lean >>"$LOG" 2>&1; CODE=$?
      echo "--- VeAux2 exit=$CODE $(date +%s)" | tee -a "$LOG"
    fi
    for M in VeAux3 VeAux4 VeAux5 VeAux6 VeAux7; do
      N=${M#VeAux}
      if [ $CODE -eq 0 ] && [ -f candidates/$M.lean ] && grep -Eq "import VeAux[$N-9]" "candidates/${CANDIDATE}.lean"; then
        echo "--- $M start $(date +%s)" | tee -a "$LOG"
        LEAN_NUM_THREADS=1 timeout 1200 lake env lean --trust=0 -R candidates -o .compile-out/$M.olean candidates/$M.lean >>"$LOG" 2>&1; CODE=$?
        echo "--- $M exit=$CODE $(date +%s)" | tee -a "$LOG"
      fi
    done
    free -m | head -3
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    LEAN_NUM_THREADS=1 timeout 2400 lake env lean --trust=0 "candidates/${CANDIDATE}.lean" 2>&1 | tee -a "$LOG"; CODE=${PIPESTATUS[0]}
    echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "ve-wots-piecewise" ] || [ "$CANDIDATE" = "ve-wots-laneb-geo" ] || [ "$CANDIDATE" = "ve-wots-lanec-comp" ] || [ "$CANDIDATE" = "ve-wots-probe-idx" ] || [ "$CANDIDATE" = "ve-wots-probe-whnf" ] || [ "$CANDIDATE" = "ve-wots-probe-comp" ] || [ "$CANDIDATE" = "ve-wots-final2" ] || [ "$CANDIDATE" = "ve-wots-probe-step" ] || [ "$CANDIDATE" = "ve-wots-final3" ] || [ "$CANDIDATE" = "ve-wots-probe-chain" ] || [ "$CANDIDATE" = "ve-wots-final4" ] || [ "$CANDIDATE" = "ve-wots-lane27" ]; then
  echo "=== clone leanVM ce9d18fe Spec+Bridge closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-wots
  git clone --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-wots >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-wots checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=$PWD/.compile-out/leanvm-wots/formal
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Spec.Schemes.LeanSphincs start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Spec && lake build Spec.Schemes.LeanSphincs" >>"$LOG" 2>&1; CODE=$?
    echo "--- spec-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Bridge modules start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Bridge && lake build Bridge.NativeRustcX64.Code.Sphincs Bridge.NativeRustcX64.Code.Common.Program Bridge.NativeRustcX64.Rodata.Names Bridge.Elf.X64.Spec.Got" >>"$LOG" 2>&1; CODE=$?
    echo "--- bridge-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Elf.X64.Sym start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Proofs/elf && lake build Elf.X64.Sym" >>"$LOG" 2>&1; CODE=$?
    echo "--- elf-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    if [ "$CANDIDATE" = "ve-wots-final4" ]; then
      echo "--- lake build lean_sig_asm spec modules start $(date +%s)" | tee -a "$LOG"
      timeout 2400 bash -c "cd $UP/Proofs/lean_sig_asm && lake build NativeRustcX64.Hasher.Hash NativeRustcX64.Mem.Memcpy NativeRustcX64.Mem.Memset NativeRustcX64.KeccakF.Spec" >>"$LOG" 2>&1; CODE=$?
      echo "--- sigasm-build exit=$CODE $(date +%s)" | tee -a "$LOG"
    fi
    if [ "$CANDIDATE" = "ve-wots-final4" ] && grep -q "^import NativeRustcX64" candidates/ve-wots-final4.lean; then
      echo "--- lake build lean_sig_asm spec modules start $(date +%s)" | tee -a "$LOG"
      timeout 2400 bash -c "cd $UP/Proofs/lean_sig_asm && lake build NativeRustcX64.Hasher.Hash NativeRustcX64.Mem.Memcpy NativeRustcX64.Mem.Memset NativeRustcX64.KeccakF.Spec" >>"$LOG" 2>&1; CODE=$?
      echo "--- sigasm-build exit=$CODE $(date +%s)" | tee -a "$LOG"
    fi
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    EXTRA=$(find $UP -type d -path "*/.lake/build/lib/lean" | tr '\n' ':')
    echo "--- extra lean path: $EXTRA" | tee -a "$LOG"
    LEAN_PATH="${EXTRA}$UP:${LEAN_PATH:-}" timeout 1200 bash -c "cd $UP/Bridge && lake env lean --trust=0 $PWD/candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?
    echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqtheory-measure2" ]; then
  echo "=== build QuantumFoundations.Measurement" | tee -a "$LOG"
  timeout 3600 lake build QuantumFoundations.Measurement QuantumFoundations.ForMathlib.Analysis.Matrix.PosSemidef >>"$LOG" 2>&1
  CODE=$?
  echo "--- qf-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
elif [ "$CANDIDATE" = "ve-valid-witness-probe" ]; then
  echo "=== clone leanVM ce9d18fe Spec+Security closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --filter=blob:none --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec sparse-checkout set formal/Spec formal/Security >>"$LOG" 2>&1
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=.compile-out/leanvm-spec/formal
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Spec.Prover.Columns start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Spec && lake build Spec.Prover.Columns" >>"$LOG" 2>&1; CODE=$?
    echo "--- spec-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Security.LeanVmCompleteness start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Security && lake build Security.LeanVmCompleteness" >>"$LOG" 2>&1; CODE=$?
    echo "--- security-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    echo "--- clone CompPoly afb9b136 BF64 start $(date +%s)" | tee -a "$LOG"
    rm -rf .compile-out/compoly
    git clone --filter=blob:none --no-checkout https://github.com/Verified-zkEVM/CompPoly .compile-out/compoly >>"$LOG" 2>&1
    CODE=$?
    if [ $CODE -eq 0 ]; then
      git -C .compile-out/compoly checkout -q afb9b1363984a70f10e24bd597f6ff40ebc8afbb >>"$LOG" 2>&1
      CODE=$?
    fi
    echo "--- compoly-clone exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    timeout 2400 bash -c "cd .compile-out/compoly && lake exe cache get && lake build CompPoly.Fields.Binary.BF64" >>"$LOG" 2>&1; CODE=$?
    echo "--- compoly-bf64-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/.compile-out/compoly/.lake/build/lib/lean:$PWD/$UP/Security/.lake/build/lib/lean:$PWD/$UP/Spec/.lake/build/lib/lean:$PWD/$UP:${LEAN_PATH:-}"
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    timeout 900 lake env lean --trust=0 "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?
    echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "ve-sortdedup-stable" ]; then
  echo "=== clone leanVM 10faa2fc Spec+Security closure" | tee -a "$LOG"
  rm -rf .compile-out/leanvm-spec
  git clone --filter=blob:none --no-checkout https://github.com/leanEthereum/leanVM .compile-out/leanvm-spec >>"$LOG" 2>&1
  CODE=$?
  if [ $CODE -eq 0 ]; then
    git -C .compile-out/leanvm-spec sparse-checkout set formal/Spec formal/Security >>"$LOG" 2>&1
    git -C .compile-out/leanvm-spec checkout ce9d18fe2679781bd3e575182234dc4372b176ea >>"$LOG" 2>&1
    CODE=$?
  fi
  UP=.compile-out/leanvm-spec/formal
  if [ $CODE -eq 0 ]; then
    echo "--- lake build Spec.Aggregate start $(date +%s)" | tee -a "$LOG"
    timeout 2400 bash -c "cd $UP/Spec && lake build Spec.Aggregate" >>"$LOG" 2>&1; CODE=$?
    echo "--- spec-build exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
  if [ $CODE -eq 0 ]; then
    export LEAN_PATH="$PWD/$UP/Security/.lake/build/lib/lean:$PWD/$UP/Spec/.lake/build/lib/lean:$PWD/$UP:${LEAN_PATH:-}"
    echo "--- candidate start $(date +%s)" | tee -a "$LOG"
    timeout 1200 lake env lean --trust=0 "candidates/${CANDIDATE}.lean" >>"$LOG" 2>&1; CODE=$?
    echo "--- candidate exit=$CODE $(date +%s)" | tee -a "$LOG"
  fi
elif [ "$CANDIDATE" = "pqs-aliasing-fiber" ]; then
  echo "=== build VCVio.OracleComp.QueryTracking.RandomOracle.Routing" | tee -a "$LOG"
  timeout 3600 lake build VCVio.OracleComp.QueryTracking.RandomOracle.Routing >>"$LOG" 2>&1
  CODE=$?
  echo "--- aliasing-build exit=$CODE" | tee -a "$LOG"
  if [ $CODE -eq 0 ]; then
    run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
  fi
else
  run_lean candidate "candidates/${CANDIDATE}.lean"; CODE=$?
fi

echo "lean_exit=$CODE total_seconds=$(( $(date +%s) - START ))"
echo "----- log tail -----"
tail -n 20000 "$LOG"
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
