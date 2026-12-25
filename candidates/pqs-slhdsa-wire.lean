import HashSig.SLHDSA.Security.Wire
import HashSig.SLHDSA.Concrete.Prehash
import Mathlib.Tactic

namespace Contribution

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security
open SLHDSA.Concrete.Prehash (Algorithm)
open scoped ENNReal

/-- Total digest bytes of a registry pre-hash algorithm. The checked digest
never fails (`Algorithm.digest_eq_ok`), so no `Except` is needed here. -/
def digestList (alg : Algorithm) (msg : List Byte) : List Byte :=
  (alg.digestRaw msg).data.toList

theorem digestList_length (alg : Algorithm) (msg : List Byte) :
    (digestList alg msg).length = alg.outputLength := by
  simp only [digestList, Array.length_toList]
  exact Algorithm.digestRaw_size alg msg

private theorem append_inj_of_length_eq {α : Type*} {l₁ l₂ r₁ r₂ : List α}
    (hlen : l₁.length = l₂.length) (h : l₁ ++ r₁ = l₂ ++ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  revert l₂ hlen h
  induction l₁ with
  | nil =>
      intro l₂ hlen h
      cases l₂ with
      | nil => exact ⟨rfl, by simpa using h⟩
      | cons y ys => simp at hlen
  | cons x xs ih =>
      intro l₂ hlen h
      cases l₂ with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨hxs, hr⟩ := ih hlen h.2
          exact ⟨by rw [h.1, hxs], hr⟩

private theorem length_eq_of_ofNat_eq {m n : ℕ} (hm : m ≤ 255) (hn : n ≤ 255)
    (h : UInt8.ofNat m = UInt8.ofNat n) : m = n := by
  have h2 := congrArg UInt8.toNat h
  have h2' : m % 256 = n % 256 := h2
  omega

private theorem oidDer_length (alg : Algorithm) : alg.oidDer.length = 11 := by
  cases alg <;> rfl

private theorem alg_eq_of_oidDer_eq {alg₁ alg₂ : Algorithm}
    (h : alg₁.oidDer = alg₂.oidDer) : alg₁ = alg₂ := by
  cases alg₁ <;> cases alg₂ <;> (first
    | rfl
    | exact absurd h (by decide))

/-- A pure or pre-hash external SLH-DSA signing request at fixed parameters.
The context obeys the FIPS 205 one-byte bound and a pre-hash algorithm meets
the §10.2 strength policy `2n ≤ outputLength` for these parameters. -/
inductive ExtRequest (p : Params) where
  | pure (ctx msg : List Byte) (hctx : ctx.length ≤ 255)
  | prehash (ctx : List Byte) (alg : Algorithm) (msg : List Byte)
      (hctx : ctx.length ≤ 255) (hvalid : alg.ValidFor p)

namespace ExtRequest

/-- FIPS 205 Algorithms 22/23 message input `M'`, as a total function:
pure `0x00 || len(ctx) || ctx || M`, pre-hash
`0x01 || len(ctx) || ctx || OID || PH(M)`. -/
def encode {p : Params} : ExtRequest p → List Byte
  | .pure ctx msg _ => [0, UInt8.ofNat ctx.length] ++ ctx ++ msg
  | .prehash ctx alg msg _ _ =>
      [1, UInt8.ofNat ctx.length] ++ ctx ++ alg.oidDer ++ digestList alg msg

@[simp] theorem encode_pure {p : Params} (ctx msg : List Byte)
    (hctx : ctx.length ≤ 255) :
    (ExtRequest.pure ctx msg hctx : ExtRequest p).encode =
      [0, UInt8.ofNat ctx.length] ++ ctx ++ msg := rfl

@[simp] theorem encode_prehash {p : Params} (ctx : List Byte) (alg : Algorithm)
    (msg : List Byte) (hctx : ctx.length ≤ 255) (hvalid : alg.ValidFor p) :
    (ExtRequest.prehash ctx alg msg hctx hvalid : ExtRequest p).encode =
      [1, UInt8.ofNat ctx.length] ++ ctx ++ alg.oidDer ++ digestList alg msg := rfl

/-- The pure encoding is exactly the upstream external encoder. -/
theorem encode_pure_eq_external {p : Params} (ctx msg : List Byte)
    (hctx : ctx.length ≤ 255) :
    External.encodePureMessage ctx msg =
      .ok (ExtRequest.encode (.pure ctx msg hctx : ExtRequest p)) := by
  simp only [External.encodePureMessage_eq_ok ctx msg hctx, encode_pure]

/-- **Collision characterisation.** Equal encodings of external requests are
either the same request, or two pre-hash requests with the same context and
algorithm, different messages, and equal digests. There is no pure/pre-hash
cross collision, no context-boundary ambiguity, and no cross-algorithm
collision: the only remaining collision source is a digest collision for one
fixed strength-valid algorithm. -/
theorem eq_or_collision {p : Params} {a b : ExtRequest p}
    (h : a.encode = b.encode) :
    a = b ∨ ∃ (ctx : List Byte) (alg : Algorithm) (m m' : List Byte)
      (hctx : ctx.length ≤ 255) (hvalid : alg.ValidFor p),
      a = .prehash ctx alg m hctx hvalid ∧
      b = .prehash ctx alg m' hctx hvalid ∧
      m ≠ m' ∧ digestList alg m = digestList alg m' := by
  cases a with
  | pure ctx₁ msg₁ hctx₁ =>
      cases b with
      | pure ctx₂ msg₂ hctx₂ =>
          simp only [encode_pure, List.append_assoc, List.cons_append,
            List.nil_append] at h
          injection h with hdom htail
          injection htail with hlen hbody
          obtain ⟨hctx, hmsg⟩ :=
            append_inj_of_length_eq (length_eq_of_ofNat_eq hctx₁ hctx₂ hlen) hbody
          subst ctx₂
          subst msg₂
          exact Or.inl rfl
      | prehash ctx₂ alg₂ msg₂ hctx₂ hvalid₂ =>
          simp only [encode_pure, encode_prehash, List.append_assoc,
            List.cons_append, List.nil_append] at h
          injection h with h01 htail
          exact absurd h01 (by decide)
  | prehash ctx₁ alg₁ msg₁ hctx₁ hvalid₁ =>
      cases b with
      | pure ctx₂ msg₂ hctx₂ =>
          simp only [encode_prehash, encode_pure, List.append_assoc,
            List.cons_append, List.nil_append] at h
          injection h with h10 htail
          exact absurd h10 (by decide)
      | prehash ctx₂ alg₂ msg₂ hctx₂ hvalid₂ =>
          simp only [encode_prehash, List.append_assoc, List.cons_append,
            List.nil_append] at h
          injection h with hdom htail
          injection htail with hlen hbody
          obtain ⟨hctx, hrest⟩ :=
            append_inj_of_length_eq (length_eq_of_ofNat_eq hctx₁ hctx₂ hlen) hbody
          obtain ⟨hoid, hdig⟩ :=
            append_inj_of_length_eq (by rw [oidDer_length, oidDer_length]) hrest
          have halg : alg₁ = alg₂ := alg_eq_of_oidDer_eq hoid
          subst ctx₂
          subst alg₂
          by_cases hm : msg₁ = msg₂
          · subst msg₂
            exact Or.inl rfl
          · exact Or.inr ⟨ctx₁, alg₁, msg₁, msg₂, hctx₁, hvalid₁, rfl, rfl, hm, hdig⟩

end ExtRequest

/-- Sharpness: every registry digest has a collision, so the collision term
below cannot be dropped in general. -/
theorem exists_digest_collision (alg : Algorithm) :
    ∃ m m' : List Byte, m ≠ m' ∧ digestList alg m = digestList alg m' := by
  obtain ⟨a, b, hab, hdig⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(digestList alg (List.replicate n 0)).toArray, by
      simp [digestList_length]⟩ : Vector Byte alg.outputLength))
  refine ⟨List.replicate a 0, List.replicate b 0, ?_, ?_⟩
  · intro h
    apply hab
    have := congrArg List.length h
    simpa using this
  · have h := congrArg Vector.toList hdig
    simpa [Vector.toList] using h

section WireCollision

variable {ιh : Type} {hs : OracleSpec ιh} {M E PK WPK SK S WS : Type}

/-- The collision-reuse event of a wire adversary, in the same experiment
and probability space as its strong forgery: the returned pair verifies,
its raw signature was returned by the signing oracle for a different
request, and the two requests have the same encoded message. -/
noncomputable def wireCollisionExperiment
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK)
    (sig : CanonicalEncoding S WS)
    (adv : StrongUnforgeableAdversary (Wire.scheme alg message pk sig)) :
    OracleComp (unifSpec + hs) Bool := by
  classical
  exact do
  let (key, sk) ← alg.keygen
  let ((msg, raw), log) ←
    (Wire.scheme alg message pk sig).runWithSigningOracle (pk.encode key) sk
      (adv.main (pk.encode key))
  let verified ← alg.verify key (message msg) (sig.read raw)
  return verified && decide (∃ entry ∈ log, entry.1 ≠ msg ∧
    message entry.1 = message msg ∧ entry.2 = raw)

noncomputable def wireCollisionAdvantage [DecidableEq ιh]
    [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK)
    (sig : CanonicalEncoding S WS)
    (adv : StrongUnforgeableAdversary (Wire.scheme alg message pk sig)) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (romImpl hs)
      (wireCollisionExperiment alg message pk sig adv)).run
      (∅ : hs.QueryCache)}[z.1 = true]

/-- Freshness transport without injectivity: a fresh accepted wire pair is
either a fresh structured pair for the named reduction, or a collision
reuse. This is `Wire.prEvent_strongUnforgeableExperiment_le` with its
`Function.Injective message` hypothesis replaced by the exact collision
event that hypothesis was excluding. -/
theorem prEvent_wire_le_reduce_add_collision
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK)
    (sig : CanonicalEncoding S WS)
    (adv : StrongUnforgeableAdversary (Wire.scheme alg message pk sig))
    {σ : Type} (so : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (strongUnforgeableExperiment adv)).run state}[z.1 = true] ≤
      Pr{let z ← (simulateQ so (strongUnforgeableExperiment (Wire.reduce alg message pk sig adv))).run state}[z.1 = true] +
      Pr{let z ← (simulateQ so (wireCollisionExperiment alg message pk sig adv)).run state}[z.1 = true] := by
  classical
  rw [Wire.strongUnforgeableExperiment_reduce]
  simp only [strongUnforgeableExperiment, wireCollisionExperiment, Wire.scheme, simulateQ_bind,
    StateT.run_bind, bind_map_left]
  apply prEvent_bind_le_add_of_forall_le
  rintro ⟨⟨key, sk⟩, st⟩
  apply prEvent_bind_le_add_of_forall_le
  rintro ⟨⟨⟨msg, raw⟩, log⟩, st'⟩
  simp only [CanonicalEncoding.decode_encode]
  cases hd : sig.decode raw with
  | none => simp [StateT.run_pure]
  | some s =>
    have hr : sig.read raw = s := by simp [CanonicalEncoding.read, hd]
    simp only [hr]
    apply prEvent_bind_le_add_of_forall_le
    rintro ⟨verified, st''⟩
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, signingLogContains]
    by_cases hf : (⟨msg, raw⟩ : (_ : E) × WS) ∈ log
    · simp [hf]
    · by_cases hstruct : (⟨message msg, s⟩ : (_ : M) × S) ∈
          Wire.decodeLog message sig log
      · obtain ⟨⟨m, r⟩, hw, hdec⟩ := List.mem_filterMap.mp hstruct
        cases hdr : sig.decode r with
        | none => simp [Wire.decodeLog, hdr] at hdec
        | some t =>
          change (fun s => (⟨message m, s⟩ : (_ : M) × S)) <$> sig.decode r = _ at hdec
          rw [hdr] at hdec
          have heq := Option.some.inj hdec
          have hmsg : message m = message msg := congrArg Sigma.fst heq
          have ht : t = s := by
            have hpair : message m = message msg ∧ t = s := by simpa using heq
            exact hpair.2
          subst t
          have hr2 : r = raw := ((sig.decode_eq_some_iff _ _).mp hdr).trans
            ((sig.decode_eq_some_iff _ _).mp hd).symm
          have hmne : m ≠ msg := by
            intro hme
            apply hf
            subst hme
            subst hr2
            exact hw
          by_cases hv : verified
          · have hex : ∃ a, (⟨a, raw⟩ : (_ : E) × WS) ∈ log ∧ a ≠ msg ∧
                message a = message msg :=
              ⟨m, by subst hr2; exact hw, hmne, hmsg⟩
            simp [hf, hstruct, hv, hex]
          · simp [hf, hv]
      · by_cases hv : verified
        · simp [hf, hstruct, hv]
        · simp [hf, hv]

/-- The advantage form: wire strong advantage is at most the structured
reduction's advantage plus the collision-reuse advantage, with no
injectivity hypothesis on the message encoding. -/
theorem strongUnforgeableAdvantage_wire_le
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK)
    (sig : CanonicalEncoding S WS)
    (adv : StrongUnforgeableAdversary (Wire.scheme alg message pk sig)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom hs) adv ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom hs)
        (Wire.reduce alg message pk sig adv) +
      wireCollisionAdvantage alg message pk sig adv := by
  let : MeasurableSpace (Bool × hs.QueryCache) := ⊤
  have h := prEvent_wire_le_reduce_add_collision alg message pk sig adv
    (romImpl hs) (∅ : hs.QueryCache)
  rw [SignatureAlg.strongUnforgeableAdvantage, SignatureAlg.strongUnforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  rw [wireCollisionAdvantage]
  simpa only [prEvent_eq_evalDist_of_discrete, Set.preimage, Set.mem_singleton_iff] using h

end WireCollision

/-- Mixed pure + pre-hash SLH-DSA over the single SHAKE oracle, exposing
byte-list keys and signatures parsed by the strict FIPS codecs. This is the
external interface whose pure half is `wireShakeScheme`; pre-hashing is the
separate collision term its documentation leaves open. -/
noncomputable abbrev extWireScheme (vp : ValidatedParams)
    (optRand : PublicKeyCore (shakeCore vp) → ProbComp (shakeCore vp).Y)
    (pkSeedDist : ProbComp (shakeCore vp).PkSeed) :=
  Wire.scheme (shakeRomScheme vp optRand pkSeedDist)
    (ExtRequest.encode (p := vp.params))
    (publicKeyCodec (Concrete.shakeWireCodec vp.params)).canonicalEncoding
    (signatureCodec vp (Concrete.shakeWireCodec vp.params)).canonicalEncoding

/-- The collision-reuse advantage of an external-interface adversary. By
`ExtRequest.eq_or_collision`, a collision reuse is necessarily a digest
collision for one fixed strength-valid pre-hash algorithm at one context. -/
noncomputable abbrev extCollisionAdvantage (set : FipsParameterSet)
    {optRand : PublicKeyCore (shakeCore set.validatedParams) →
      ProbComp (shakeCore set.validatedParams).Y}
    (adv : StrongUnforgeableAdversary (extWireScheme set.validatedParams optRand
      ($ᵗ (shakeCore set.validatedParams).PkSeed))) : ℝ≥0∞ :=
  wireCollisionAdvantage (shakeRomScheme set.validatedParams optRand
      ($ᵗ (shakeCore set.validatedParams).PkSeed))
    (ExtRequest.encode (p := set.validatedParams.params))
    (publicKeyCodec (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding
    (signatureCodec set.validatedParams
      (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding adv

set_option maxHeartbeats 1600000 in
/-- **External SLH-DSA strong unforgeability with the pre-hash collision
term.** At every FIPS parameter set, an adversary against the mixed
pure + pre-hash wire interface with hash budget `qh` and signing budget
`qs` forges with probability at most the pure wire bound
`byteBound + honestAdrsCount / 2^256 * weakSeedFactor …` plus its
collision-reuse advantage. The collision characterisation shows the extra
term is exactly a same-context, same-algorithm digest collision; the
sharpness witness shows it cannot be dropped. -/
theorem result :
    (∀ (set : FipsParameterSet)
      (optRand : PublicKeyCore (shakeCore set.validatedParams) →
        ProbComp (shakeCore set.validatedParams).Y)
      (adv : StrongUnforgeableAdversary (extWireScheme set.validatedParams optRand
        ($ᵗ (shakeCore set.validatedParams).PkSeed)))
      {qh qs : ℕ}, adv.RomQueryBound qh qs →
      strongUnforgeableAdvantage (shakeRuntime set.validatedParams) adv ≤
        byteBound set.validatedParams qh qs +
          honestAdrsCount set.validatedParams / 2 ^ 256 *
            weakSeedFactor set.validatedParams
              (everySeedBound set.validatedParams qh qs) +
          extCollisionAdvantage set adv) ∧
    (∀ (set : FipsParameterSet)
      (adv : StrongUnforgeableAdversary (extWireScheme set.validatedParams
        (fun _ => $ᵗ (shakeCore set.validatedParams).Y)
        ($ᵗ (shakeCore set.validatedParams).PkSeed)))
      {qh qs : ℕ}, adv.RomQueryBound qh qs →
      strongUnforgeableAdvantage (shakeRuntime set.validatedParams) adv ≤
        byteBoundHedged set.validatedParams qh qs +
          honestAdrsCount set.validatedParams / 2 ^ 256 *
            weakSeedFactor set.validatedParams
              (everySeedBoundHedged set.validatedParams qh qs) +
          extCollisionAdvantage set adv) ∧
    (∀ {p : Params} {a b : ExtRequest p}, a.encode = b.encode →
      a = b ∨ ∃ (ctx : List Byte) (alg : Algorithm) (m m' : List Byte)
        (hctx : ctx.length ≤ 255) (hvalid : alg.ValidFor p),
        a = .prehash ctx alg m hctx hvalid ∧
        b = .prehash ctx alg m' hctx hvalid ∧
        m ≠ m' ∧ digestList alg m = digestList alg m') ∧
    (∀ alg : Algorithm,
      ∃ m m' : List Byte, m ≠ m' ∧ digestList alg m = digestList alg m') := by
  refine ⟨?_, ?_, fun h => ExtRequest.eq_or_collision h, exists_digest_collision⟩
  · intro set optRand adv qh qs hadv
    have hwire := strongUnforgeableAdvantage_wire_le
      (shakeRomScheme set.validatedParams optRand
        ($ᵗ (shakeCore set.validatedParams).PkSeed))
      (ExtRequest.encode (p := set.validatedParams.params))
      (publicKeyCodec (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding
      (signatureCodec set.validatedParams
        (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding adv
    have hbound := shakeStrongAdvantage_le_securityBound_validatedParams set
      (Wire.reduce (shakeRomScheme set.validatedParams optRand
          ($ᵗ (shakeCore set.validatedParams).PkSeed))
        (ExtRequest.encode (p := set.validatedParams.params))
        (publicKeyCodec (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding
        (signatureCodec set.validatedParams
          (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding adv)
      (Wire.romQueryBound_reduce _ _ _ _ _ hadv)
    rw [shakeStrongAdvantage_def] at hbound
    exact hwire.trans (add_le_add hbound le_rfl)
  · intro set adv qh qs hadv
    have hwire := strongUnforgeableAdvantage_wire_le
      (shakeRomScheme set.validatedParams
        (fun _ => $ᵗ (shakeCore set.validatedParams).Y)
        ($ᵗ (shakeCore set.validatedParams).PkSeed))
      (ExtRequest.encode (p := set.validatedParams.params))
      (publicKeyCodec (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding
      (signatureCodec set.validatedParams
        (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding adv
    have hbound := shakeStrongAdvantage_le_securityBound_hedged_validatedParams set
      (Wire.reduce (shakeRomScheme set.validatedParams
          (fun _ => $ᵗ (shakeCore set.validatedParams).Y)
          ($ᵗ (shakeCore set.validatedParams).PkSeed))
        (ExtRequest.encode (p := set.validatedParams.params))
        (publicKeyCodec (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding
        (signatureCodec set.validatedParams
          (Concrete.shakeWireCodec set.validatedParams.params)).canonicalEncoding adv)
      (Wire.romQueryBound_reduce _ _ _ _ _ hadv)
    rw [shakeStrongAdvantage_def] at hbound
    exact hwire.trans (add_le_add hbound le_rfl)

end Contribution

#print axioms Contribution.result
