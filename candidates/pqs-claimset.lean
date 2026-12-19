import EthLib.Cryptography.Proofs.Xmss.ClaimSet
import Mathlib.Tactic

namespace Contribution

open EthLib.Base EthLib.Cryptography.Xmss

private theorem decode_nil : decodeClaimEntries [] = some [] := by
  rw [decodeClaimEntries]
  simp

private theorem decode_append_aux (rest : List UInt8) :
    ∀ n (bytes : List UInt8), bytes.length = n →
      ∀ entries, decodeClaimEntries bytes = some entries →
        decodeClaimEntries (bytes ++ rest) =
          (decodeClaimEntries rest).map (entries ++ ·) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro bytes length entries decoded
    by_cases empty : bytes = []
    · subst empty
      rw [decode_nil, Option.some.injEq] at decoded
      subst decoded
      simp
    · rw [decodeClaimEntries, dite_eq_right empty] at decoded
      by_cases fits : claimEntrySize ≤ bytes.length
      · rw [dite_eq_left fits] at decoded
        obtain ⟨tail, tailDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
        have nonempty : bytes ++ rest ≠ [] := by simp [empty]
        have fits' : claimEntrySize ≤ (bytes ++ rest).length := by
          simp only [List.length_append]
          omega
        have shorter : (bytes.drop claimEntrySize).length < n := by
          have hpos : 0 < claimEntrySize := by decide
          have hlen := List.length_pos_of_ne_nil empty
          simp only [List.length_drop]
          omega
        rw [decodeClaimEntries, dite_eq_right nonempty, dite_eq_left fits',
          List.take_append_of_le_length fits,
          List.drop_append_of_le_length fits,
          ih _ shorter _ rfl tail tailDecoded]
        cases decodeClaimEntries rest <;> simp
      · rw [dite_eq_right fits] at decoded
        cases decoded

private theorem decode_append {bytes : List UInt8} (rest : List UInt8)
    {entries : List (XMSSClaim × XMSSSignature)}
    (decoded : decodeClaimEntries bytes = some entries) :
    decodeClaimEntries (bytes ++ rest) =
      (decodeClaimEntries rest).map (entries ++ ·) :=
  decode_append_aux rest _ bytes rfl entries decoded

private theorem decode_flatMap {α : Type} (bytes : α → List UInt8)
    (entries : α → List (XMSSClaim × XMSSSignature)) :
    ∀ items : List α,
      (∀ item ∈ items, decodeClaimEntries (bytes item) = some (entries item)) →
      decodeClaimEntries (items.flatMap bytes) = some (items.flatMap entries)
  | [], _ => by simpa using decode_nil
  | item :: items, decoded => by
    rw [List.flatMap_cons, decode_append _ (decoded item (by simp)),
      decode_flatMap bytes entries items fun other member =>
        decoded other (by simp [member])]
    simp

private theorem decode_entry_encode (entry : XMSSClaim × XMSSSignature) :
    decodeClaimEntry (encodeClaimEntry entry) = entry := by
  obtain ⟨⟨⟨key⟩, message⟩, signature⟩ := entry
  simp only [decodeClaimEntry, encodeClaimEntry, Prod.mk.injEq, XMSSPubkey.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList]; omega))
      [List.getD_eq_getElem?_getD]
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList]; omega))
      [List.getD_eq_getElem?_getD]
  · ext i bound
    simp (disch := (simp only [List.length_append, Vector.length_toList]; omega))
      [List.getD_eq_getElem?_getD, show 64 + i - 32 - 32 = i by omega]

private theorem encode_length (entry : XMSSClaim × XMSSSignature) :
    (encodeClaimEntry entry).length = claimEntrySize := by
  simp only [encodeClaimEntry, claimEntrySize, List.length_append, Vector.length_toList]

private theorem decode_encode_single (entry : XMSSClaim × XMSSSignature) :
    decodeClaimEntries (encodeClaimEntry entry) = some [entry] := by
  have length := encode_length entry
  have nonempty : encodeClaimEntry entry ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length]; decide)
  rw [decodeClaimEntries, dite_eq_right nonempty, dite_eq_left length.ge,
    List.take_of_length_le length.le, List.drop_of_length_le length.le,
    decode_nil, decode_entry_encode]
  rfl

private theorem decode_encode (entries : List (XMSSClaim × XMSSSignature)) :
    decodeClaimEntries (entries.flatMap encodeClaimEntry) = some entries := by
  simpa using decode_flatMap encodeClaimEntry (fun entry => [entry]) entries
    fun entry _ => decode_encode_single entry

private theorem accept_iff
    (verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool)
    (statements : Array XMSSAggregateStatement)
    (entries : List (XMSSClaim × XMSSSignature)) :
    (XMSSChecks.claimSet verify).verifyAggregates statements
        ⟨(entries.flatMap encodeClaimEntry).toArray⟩ = true ↔
      (∀ entry ∈ entries,
        entry.1 ∈ XMSSAggregateStatement.claims statements ∧
          verify entry.1.1 entry.1.2 entry.2 = true) ∧
      ∀ claim ∈ XMSSAggregateStatement.claims statements,
        ∃ entry ∈ entries, entry.1 = claim := by
  unfold XMSSChecks.claimSet
  dsimp only
  simp [decode_encode, List.all_eq_true, List.any_eq_true]

private theorem filter_sublist_length_le {α : Type} {p : α → Prop} [DecidablePred p]
    {small big : List α} (h : List.Sublist small big) :
    (big.filter p).length ≤
      ((small.filter p).length + (big.length - small.length)) := by
  induction h with
  | slnil => simp
  | cons a h ih =>
    have hlen := h.length_le
    by_cases ha : p a <;> simp [ha] <;> omega
  | cons_cons a h ih =>
    have hlen := h.length_le
    by_cases ha : p a <;> simp [ha] <;> omega

private theorem length_filter_add_not {α : Type} (q : α → Bool) (l : List α) :
    (l.filter q).length + (l.filter fun x => !q x).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : q a <;> simp [ha] <;> omega

private theorem sum_map_const {α : Type} (l : List α) (n : Nat) :
    (l.map fun _ => n).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_filter_le_length (claims : List XMSSClaim)
    (entries : List (XMSSClaim × XMSSSignature)) (hnodup : claims.Nodup)
    (hmem : ∀ entry ∈ entries, entry.1 ∈ claims) :
    (claims.map fun claim =>
      (entries.filter fun entry => entry.1 = claim).length).sum ≤ entries.length := by
  induction claims generalizing entries with
  | nil =>
    cases entries with
    | nil => simp
    | cons entry entries =>
      exact absurd (hmem entry (by simp)) (by simp)
  | cons claim claims ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2 (entries := entries.filter fun entry => ¬ entry.1 = claim)
      (by
        intro entry hentry
        rw [List.mem_filter] at hentry
        have h := hmem entry hentry.1
        rw [List.mem_cons] at h
        exact h.resolve_left (fun he => (of_decide_eq_true hentry.2) he))
    have hfilter :
        (claims.map fun other =>
          ((entries.filter fun entry => ¬ entry.1 = claim).filter
            fun entry => entry.1 = other).length) =
        claims.map fun other =>
          (entries.filter fun entry => entry.1 = other).length := by
      apply List.map_congr_left
      intro other hother
      have hne : other ≠ claim := fun he => hnodup.1 (he ▸ hother)
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro entry _
      by_cases he : entry.1 = other <;> simp [he, hne, Ne.symm hne]
    rw [hfilter] at ih'
    have hdec : (entries.filter fun entry => ¬ entry.1 = claim) =
        entries.filter fun entry => !decide (entry.1 = claim) := by
      apply List.filter_congr
      intro entry _
      simp [decide_not]
    rw [hdec] at ih'
    have hsplit := length_filter_add_not
      (fun entry : XMSSClaim × XMSSSignature => decide (entry.1 = claim)) entries
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem bytes_length (entries : List (XMSSClaim × XMSSSignature)) :
    (entries.flatMap encodeClaimEntry).length = entries.length * 1620 := by
  rw [List.length_flatMap]
  have h : (entries.map fun entry => (encodeClaimEntry entry).length) =
      entries.map fun _ => 1620 := by
    apply List.map_congr_left
    intro entry _
    rw [encode_length]
    decide
  rw [h, sum_map_const]

/-- **Exact erasure-redundancy frontier for leanXMSS claim-set proofs.**

Upstream `EthLib.Cryptography.Proofs.Xmss.ClaimSet` (pinned
EthLib@7e6e4b91) defines `XMSSChecks.claimSet`, whose acceptance of an
encoded entry list is exact claim coverage with a verifying signature per
entry, and notes each entry costs 1,620 bytes. It does not price erasure
resilience: how many entries may be deleted from a claim-set proof while
every remaining proof is still accepted, nor the minimum redundancy bytes.

For every single-signature check, statements and deletion budget `d`:

1. An entry list survives every deletion of at most `d` entries (every
   sublist obtained by deleting at most `d` entries is still accepted by
   `XMSSChecks.claimSet`) iff every entry is a statement claim with a
   verifying signature and every statement claim occurs at least `d+1`
   times. Multiplicity `d+1` per claim is therefore exactly the erasure
   frontier: `d` copies can all be erased, `d+1` cannot.
2. Every `d`-resilient list has at least `(d+1)` times the number of
   distinct statement claims entries, hence at least
   `1620 * (d+1) * distinct` proof bytes, with the exact byte length
   `entries.length * 1620`.
3. The bound is attained: given one verifying signature per statement
   claim, repeating the distinct-claim entry list `d+1` times is
   `d`-resilient with exactly `(d+1) * distinct` entries and exactly
   `1620 * (d+1) * distinct` bytes. -/
theorem result
    (verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool)
    (statements : Array XMSSAggregateStatement) (d : Nat) :
    (∀ entries : List (XMSSClaim × XMSSSignature),
      (∀ kept : List (XMSSClaim × XMSSSignature), List.Sublist kept entries →
        entries.length ≤ (kept.length + d) →
        (XMSSChecks.claimSet verify).verifyAggregates statements
          ⟨(kept.flatMap encodeClaimEntry).toArray⟩ = true) ↔
      (∀ entry ∈ entries,
        entry.1 ∈ XMSSAggregateStatement.claims statements ∧
          verify entry.1.1 entry.1.2 entry.2 = true) ∧
      ∀ claim ∈ XMSSAggregateStatement.claims statements,
        d < (entries.filter fun entry => entry.1 = claim).length) ∧
    (∀ entries : List (XMSSClaim × XMSSSignature),
      (∀ kept : List (XMSSClaim × XMSSSignature), List.Sublist kept entries →
        entries.length ≤ (kept.length + d) →
        (XMSSChecks.claimSet verify).verifyAggregates statements
          ⟨(kept.flatMap encodeClaimEntry).toArray⟩ = true) →
      (d + 1) * (XMSSAggregateStatement.claims statements).dedup.length ≤
          entries.length ∧
        (entries.flatMap encodeClaimEntry).length = entries.length * 1620 ∧
        1620 * (d + 1) * (XMSSAggregateStatement.claims statements).dedup.length ≤
          (entries.flatMap encodeClaimEntry).length) ∧
    ((∀ claim ∈ XMSSAggregateStatement.claims statements,
        ∃ signature, verify claim.1 claim.2 signature = true) →
      ∃ entries : List (XMSSClaim × XMSSSignature),
        entries.length =
            (d + 1) * (XMSSAggregateStatement.claims statements).dedup.length ∧
          (entries.flatMap encodeClaimEntry).length =
            1620 * (d + 1) *
              (XMSSAggregateStatement.claims statements).dedup.length ∧
          ∀ kept : List (XMSSClaim × XMSSSignature), List.Sublist kept entries →
            entries.length ≤ (kept.length + d) →
            (XMSSChecks.claimSet verify).verifyAggregates statements
              ⟨(kept.flatMap encodeClaimEntry).toArray⟩ = true) := by
  classical
  set claims := XMSSAggregateStatement.claims statements with hclaims
  have hiff : ∀ entries : List (XMSSClaim × XMSSSignature),
      (∀ kept : List (XMSSClaim × XMSSSignature), List.Sublist kept entries →
        entries.length ≤ (kept.length + d) →
        (XMSSChecks.claimSet verify).verifyAggregates statements
          ⟨(kept.flatMap encodeClaimEntry).toArray⟩ = true) ↔
      (∀ entry ∈ entries, entry.1 ∈ claims ∧
          verify entry.1.1 entry.1.2 entry.2 = true) ∧
      ∀ claim ∈ claims,
        d < (entries.filter fun entry => entry.1 = claim).length := by
    intro entries
    constructor
    · intro hres
      have hvalid := (accept_iff verify statements entries).mp
        (hres entries (List.Sublist.refl entries) (by omega))
      refine ⟨hvalid.1, ?_⟩
      intro claim hclaim
      by_contra hle
      push_neg at hle
      set kept := entries.filter fun entry => ¬ entry.1 = claim with hkept
      have hsub : List.Sublist kept entries := List.filter_sublist
      have hlen : entries.length ≤ (kept.length + d) := by
        have hsplit := length_filter_add_not
          (fun entry : XMSSClaim × XMSSSignature => decide (entry.1 = claim)) entries
        have hdec : (entries.filter fun entry => ¬ entry.1 = claim) =
            entries.filter fun entry => !decide (entry.1 = claim) := by
          apply List.filter_congr
          intro entry _
          simp [decide_not]
        simp only [hkept, hdec]
        omega
      have hacc := (accept_iff verify statements kept).mp (hres kept hsub hlen)
      obtain ⟨entry, hentry, hclaim'⟩ := hacc.2 claim hclaim
      rw [hkept, List.mem_filter] at hentry
      exact (of_decide_eq_true hentry.2) hclaim'
    · rintro ⟨hvalid, hmult⟩ kept hsub hlen
      rw [accept_iff]
      refine ⟨fun entry hentry => hvalid entry (hsub.subset hentry), ?_⟩
      intro claim hclaim
      by_contra hnone
      push_neg at hnone
      have hfilter0 : (kept.filter fun entry => entry.1 = claim).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro entry hentry hEq
        exact hnone entry hentry (of_decide_eq_true hEq)
      have hle := filter_sublist_length_le (p := fun entry => entry.1 = claim) hsub
      have hmult' := hmult claim hclaim
      have hsublen := hsub.length_le
      omega
  refine ⟨hiff, ?_, ?_⟩
  · intro entries hres
    obtain ⟨hvalid, hmult⟩ := (hiff entries).mp hres
    have hsum := sum_filter_le_length claims.dedup entries claims.nodup_dedup
      (fun entry hentry => List.mem_dedup.mpr (hvalid entry hentry).1)
    have hge : (d + 1) * claims.dedup.length ≤
        (claims.dedup.map fun claim =>
          (entries.filter fun entry => entry.1 = claim).length).sum := by
      have hconst : (claims.dedup.map fun _ => d + 1).sum ≤
          (claims.dedup.map fun claim =>
            (entries.filter fun entry => entry.1 = claim).length).sum := by
        apply List.sum_le_sum
        intro x hx
        exact hmult x (List.mem_dedup.mp hx)
      simpa [sum_map_const, Nat.mul_comm] using hconst
    have hentries : (d + 1) * claims.dedup.length ≤ entries.length :=
      le_trans hge hsum
    refine ⟨hentries, bytes_length entries, ?_⟩
    rw [bytes_length]
    calc 1620 * (d + 1) * claims.dedup.length
        = 1620 * ((d + 1) * claims.dedup.length) := by ring
      _ ≤ 1620 * entries.length := Nat.mul_le_mul_left 1620 hentries
      _ = entries.length * 1620 := by ring
  · intro hsigexists
    have hexists : ∀ claim : XMSSClaim, ∃ signature,
        claim ∈ claims → verify claim.1 claim.2 signature = true := by
      intro claim
      by_cases hclaim : claim ∈ claims
      · obtain ⟨signature, hsig⟩ := hsigexists claim hclaim
        exact ⟨signature, fun _ => hsig⟩
      · exact ⟨default, fun h => absurd h hclaim⟩
    choose sig hsig using hexists
    set base := claims.dedup.map fun claim => (claim, sig claim) with hbase
    refine ⟨(List.replicate (d + 1) base).flatten, ?_, ?_, ?_⟩
    · rw [List.length_flatten]
      simp [hbase, sum_map_const]
    · rw [bytes_length, List.length_flatten]
      simp [hbase, sum_map_const]
      ring
    · rw [hiff]
      constructor
      · intro entry hentry
        rw [List.mem_flatten] at hentry
        obtain ⟨part, hpart, hentry⟩ := hentry
        rw [List.mem_replicate] at hpart
        obtain ⟨-, rfl⟩ := hpart
        rw [hbase, List.mem_map] at hentry
        obtain ⟨claim, hclaim, rfl⟩ := hentry
        exact ⟨List.mem_dedup.mp hclaim, hsig claim (List.mem_dedup.mp hclaim)⟩
      · intro claim hclaim
        have hbasefilter :
            (base.filter fun entry => entry.1 = claim).length = 1 := by
          rw [hbase, List.filter_map]
          have hcount : List.count claim claims.dedup = 1 :=
            List.count_eq_one_of_mem claims.nodup_dedup (List.mem_dedup.mpr hclaim)
          rw [List.count_eq_length_filter] at hcount
          have hbeq : (claims.dedup.filter fun x => decide (x = claim)) =
              claims.dedup.filter fun x => x == claim := by
            apply List.filter_congr
            intro x _
            by_cases h : x = claim <;> simp [h]
          simpa [Function.comp_def, hbeq] using hcount
        have hfilter :
            ((List.replicate (d + 1) base).flatten.filter
              fun entry => entry.1 = claim).length = d + 1 := by
          rw [List.filter_flatten, List.length_flatten]
          simp [hbasefilter]
        omega

end Contribution

#print axioms Contribution.result
