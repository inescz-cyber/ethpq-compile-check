import EthLib.Execution.Proofs.Transactions.Authorization
namespace Contribution

open EthLib.Base
open EthLib.Execution.Evm (GasMeter NULL_ADDRESS isValidDelegation)
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Transactions

variable {fork : Fork} {chainId : Nat} {Meter : Type} [GasMeter Meter]
  {done done' : Delegations Meter} {auth : Authorization} {authority : Address}

private theorem readsDelegable_delegate {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) (codeHash : Hash32)
    (hold : codeHash ≠ EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) →
      ∃ code, state.getCode codeHash = .ok code ∧
        (code.size = 0 || isValidDelegation code) = true) :
    ∃ code, state'.getCode codeHash = .ok code ∧
      (code.size = 0 || isValidDelegation code) = true := by
  by_cases hset : codeHash = EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth)
  · subst hset
    by_cases hempty : EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) =
        EMPTY_CODE_HASH
    · refine ⟨.empty, ?_, rfl⟩
      rw [hempty]
      simp [TransactionState.getCode]
    · exact ⟨_, getCode_delegate_self h hempty, delegationCode_delegable auth⟩
  · obtain ⟨code, hcode, hok⟩ := hold hset
    exact ⟨code, (getCode_delegate_of_ne h hset).trans hcode, hok⟩

private theorem readsDelegable_applyAuthorization
    (h : applyAuthorization fork chainId done auth = .ok done') {codeHash : Hash32}
    (hcode : ∃ code, done.state.getCode codeHash = .ok code ∧
      (code.size = 0 || isValidDelegation code) = true) :
    ∃ code, done'.state.getCode codeHash = .ok code ∧
      (code.size = 0 || isValidDelegation code) = true := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact hcode
  · exact hcode
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    exact readsDelegable_delegate hdelegate codeHash fun _ => hstate ▸ hcode

private theorem getStorage_delegate_wipe {state state' : TransactionState} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund))
    (hfork : .paris ≤ fork) (hnonce : (state.getAccount authority).nonce = 0)
    (hbalance : (state.getAccount authority).balance = 0)
    (hhash : EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) = EMPTY_CODE_HASH)
    (key : Bytes32) : state'.getStorage authority key = 0 := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce', h⟩ := bind_ok_iff.mp h
  cases h
  have hcodedAccount : coded.getAccount authority =
      { state.getAccount authority with codeHash := EMPTY_CODE_HASH } := by
    have := (getAccount_setCode hcode).1
    rwa [hhash] at this
  have hcodedNone : coded.getAccountOptional authority = none := by
    dsimp only [TransactionState.setCode] at hcode
    rw [hhash] at hcode
    obtain ⟨account, hf, htx⟩ := modifyState_eq_ok_iff.mp hcode
    have haccount : account = EthLib.Execution.State.EMPTY_ACCOUNT := by
      cases hf
      have hstore : (state.storeCode (delegationCode auth)).getAccount authority =
          state.getAccount authority := by
        dsimp only [TransactionState.storeCode]
        rw [hhash]
        simp
      cases hacc : state.getAccount authority with
      | mk nonce balance codeHash =>
        simp only [hacc] at hnonce hbalance
        simp [hstore, hacc, hnonce, hbalance, EthLib.Execution.State.EMPTY_ACCOUNT]
    subst haccount
    rw [htx]
    simp [hfork, TransactionState.accountExistsAndIsEmpty, TransactionState.destroyAccount,
      getAccountOptional_setAccount_self, EthLib.Execution.State.EMPTY_ACCOUNT]
  have hcodedStorage : coded.getStorage authority key = 0 := by
    dsimp only [TransactionState.setCode] at hcode
    rw [hhash] at hcode
    rw [getStorage_modifyState hcode authority key]
    simp [hcodedNone]
  have hbumped : state'.getAccount authority ≠ EthLib.Execution.State.EMPTY_ACCOUNT := by
    have h1 := (getAccount_incrementNonce hnonce').1
    rw [h1, hcodedAccount]
    intro he
    have := congrArg EthLib.Execution.State.Account.nonce he
    simp [hnonce, EthLib.Execution.State.EMPTY_ACCOUNT] at this
  dsimp only [TransactionState.incrementNonce] at hnonce'
  rw [getStorage_modifyState_self hnonce' (.inr hbumped) key, hcodedStorage]

private theorem account_applyAuthorization_dichotomy
    (h : applyAuthorization fork chainId done auth = .ok done')
    (hcode : ∃ code, done.state.getCode (done.state.getAccount authority).codeHash =
      .ok code ∧ (code.size = 0 || isValidDelegation code) = true) :
    (authorizationInScope chainId auth = true ∧ recoverAuthority auth = some authority ∧
        (done.state.getAccount authority).nonce = auth.nonce.toNat →
      done'.state.getAccount authority = { done.state.getAccount authority with
        nonce := (done.state.getAccount authority).nonce + 1
        codeHash := EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) } ∧
      (∃ code, done'.state.getCode
          (EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth)) = .ok code ∧
        (code.size = 0 || isValidDelegation code) = true) ∧
      ((.paris ≤ fork ∧ (done.state.getAccount authority).nonce = 0 ∧
          (done.state.getAccount authority).balance = 0 ∧
          EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) = EMPTY_CODE_HASH →
        ∀ key, done'.state.getStorage authority key = 0) ∧
      (¬(.paris ≤ fork ∧ (done.state.getAccount authority).nonce = 0 ∧
          (done.state.getAccount authority).balance = 0 ∧
          EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) = EMPTY_CODE_HASH) →
        ∀ key, done'.state.getStorage authority key =
          done.state.getStorage authority key))) ∧
    (¬(authorizationInScope chainId auth = true ∧ recoverAuthority auth = some authority ∧
        (done.state.getAccount authority).nonce = auth.nonce.toNat) →
      done'.state.getAccount authority = done.state.getAccount authority ∧
        ∀ key, done'.state.getStorage authority key =
          done.state.getStorage authority key) := by
  refine ⟨fun ⟨hscope, hrecover, hnonce⟩ => ?_, fun hnot => ?_⟩
  · obtain ⟨code, hget, hok⟩ := hcode
    have haccept : authorityAccepts done.state authority auth = .ok true := by
      simp only [authorityAccepts, getAccountCode, hget, bind, Except.bind, pure, Except.pure,
        hok, hnonce, decide_true, Bool.and_self]
    refine ⟨authority_applyAuthorization h hscope hrecover haccept, ?_, ?_, ?_⟩
    · obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
        applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
      obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
      exact readsDelegable_delegate hdelegate _ fun hne => absurd rfl hne
    · intro ⟨hfork, hn, hb, hh⟩ key
      obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
        applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
      obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
      exact getStorage_delegate_wipe hdelegate hfork (by rw [hstate]; exact hn)
        (by rw [hstate]; exact hb) hh key
    · intro hwipe key
      obtain ⟨paid, state, refund, hpay, hdelegate, rfl⟩ :=
        applyAuthorization_of_accepts_eq_ok h hscope hrecover haccept
      obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
      have hkeep : fork < .paris ∨ (paid.state.getAccount authority).nonce ≠ 0 ∨
          (paid.state.getAccount authority).balance ≠ 0 ∨
          EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode auth) ≠ EMPTY_CODE_HASH := by
        by_cases hp : fork < .paris
        · exact .inl hp
        · by_cases hn : (done.state.getAccount authority).nonce = 0
          · by_cases hb : (done.state.getAccount authority).balance = 0
            · refine .inr (.inr (.inr fun hh => hwipe ⟨?_, hn, hb, hh⟩))
              exact Nat.le_of_not_lt hp
            · exact .inr (.inr (.inl (by rw [hstate]; exact hb)))
          · exact .inr (.inl (by rw [hstate]; exact hn))
      rw [getStorage_delegate hdelegate hkeep key, hstate]
      rfl
  · rcases applyAuthorization_cases h with rfl | ⟨other, hscope, hrecover, ⟨-, rfl⟩ |
      ⟨haccept, paid, state, refund, hpay, hdelegate, rfl⟩⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · by_cases hsame : other = authority
      · subst hsame
        exact absurd ⟨hscope, hrecover, nonce_of_authorityAccepts haccept⟩ hnot
      · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
        have hout := (sameOutside_delegate hdelegate).1 authority (by simpa using Ne.symm hsame)
        refine ⟨?_, fun key => ?_⟩
        · rw [(sameOutside_delegate hdelegate).1.getAccount_eq (by simpa using Ne.symm hsame),
            hstate]
          rfl
        · rw [hout.2.1 key, hstate]
          rfl

private theorem foldlM_storage_dichotomy :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      (∃ code, start.state.getCode (start.state.getAccount authority).codeHash = .ok code ∧
        (code.size = 0 || isValidDelegation code) = true) →
      ((.paris ≤ fork ∧ (start.state.getAccount authority).nonce = 0 ∧
          (start.state.getAccount authority).balance = 0 ∧
          ∃ first ∈ (acceptedBy chainId authority
            (start.state.getAccount authority).nonce auths).head?,
            EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode first) = EMPTY_CODE_HASH) →
        ∀ key, done.state.getStorage authority key = 0) ∧
      (¬(.paris ≤ fork ∧ (start.state.getAccount authority).nonce = 0 ∧
          (start.state.getAccount authority).balance = 0 ∧
          ∃ first ∈ (acceptedBy chainId authority
            (start.state.getAccount authority).nonce auths).head?,
            EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode first) = EMPTY_CODE_HASH) →
        ∀ key, done.state.getStorage authority key = start.state.getStorage authority key)
  | [], _, _, h, _ => by
    cases h
    refine ⟨fun hw => ?_, fun _ _ => rfl⟩
    obtain ⟨-, -, -, first, hfirst, -⟩ := hw
    simp [acceptedBy] at hfirst
  | auth :: rest, start, done, h, hcode => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨hyes, hno⟩ := account_applyAuthorization_dichotomy hnext hcode
    by_cases hcount : authorizationInScope chainId auth = true ∧
        recoverAuthority auth = some authority ∧
        (start.state.getAccount authority).nonce = auth.nonce.toNat
    · obtain ⟨haccount, hreads, hwipe, hkeep⟩ := hyes hcount
      have hnextNonce : (next.state.getAccount authority).nonce =
          (start.state.getAccount authority).nonce + 1 := by rw [haccount]
      have ih := foldlM_storage_dichotomy h (by rw [haccount]; exact hreads)
      have hrestKeep : ∀ key, done.state.getStorage authority key =
          next.state.getStorage authority key := by
        apply ih.2
        rintro ⟨-, hn, -, -⟩
        rw [hnextNonce] at hn
        omega
      constructor
      · intro hw key
        rw [hrestKeep key]
        apply hwipe
        obtain ⟨hp, hn, hb, first, hfirst, hh⟩ := hw
        have hfirstEq : first = auth := by
          have htmp := hfirst
          simp [acceptedBy, hcount] at htmp
          exact htmp.symm
        exact ⟨hp, hn, hb, hfirstEq ▸ hh⟩
      · intro hw key
        rw [hrestKeep key]
        apply hkeep
        intro hstep
        apply hw
        obtain ⟨hp, hn, hb, hh⟩ := hstep
        exact ⟨hp, hn, hb, auth, by simp [acceptedBy, hcount], hh⟩
    · obtain ⟨haccount, hstorage⟩ := hno hcount
      have ih := foldlM_storage_dichotomy h
        (by rw [haccount]; exact readsDelegable_applyAuthorization hnext hcode)
      constructor
      · intro hw key
        apply ih.1
        obtain ⟨hp, hn, hb, first, hfirst, hh⟩ := hw
        refine ⟨hp, by rw [haccount]; exact hn, by rw [haccount]; exact hb, first, ?_, hh⟩
        rw [haccount]
        simpa only [acceptedBy, hcount, ↓reduceIte] using hfirst
      · intro hw key
        rw [← hstorage key]
        apply ih.2
        intro hrest
        apply hw
        obtain ⟨hp, hn, hb, first, hfirst, hh⟩ := hrest
        refine ⟨hp, by rw [← haccount]; exact hn, by rw [← haccount]; exact hb, first, ?_, hh⟩
        rw [haccount] at hfirst
        simpa only [acceptedBy, hcount, ↓reduceIte] using hfirst

theorem result {code : ByteArray} {auths : List Authorization}
    {start done : Delegations Meter}
    (h : auths.foldlM (applyAuthorization fork chainId) start = .ok done)
    (hcode : start.state.getCode (start.state.getAccount authority).codeHash = .ok code)
    (hdelegable : (code.size = 0 || isValidDelegation code) = true) :
    done.state.getAccount authority = { start.state.getAccount authority with
      nonce := (start.state.getAccount authority).nonce +
        (acceptedBy chainId authority (start.state.getAccount authority).nonce auths).length
      codeHash := delegatedCodeHash
        (acceptedBy chainId authority (start.state.getAccount authority).nonce auths)
        (start.state.getAccount authority).codeHash } ∧
    ((.paris ≤ fork ∧ (start.state.getAccount authority).nonce = 0 ∧
        (start.state.getAccount authority).balance = 0 ∧
        ∃ first ∈ (acceptedBy chainId authority
          (start.state.getAccount authority).nonce auths).head?,
          EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode first) = EMPTY_CODE_HASH) →
      (∀ key, done.state.getStorage authority key = 0) ∧
      (∃ first ∈ (acceptedBy chainId authority
          (start.state.getAccount authority).nonce auths).head?,
        first.address = NULL_ADDRESS ∨
          (first.address ≠ NULL_ADDRESS ∧
            EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode first) = EMPTY_CODE_HASH)) ∧
      ((∃ key, start.state.getStorage authority key ≠ 0) →
        ∃ key, done.state.getStorage authority key ≠
          start.state.getStorage authority key)) ∧
    (¬(.paris ≤ fork ∧ (start.state.getAccount authority).nonce = 0 ∧
        (start.state.getAccount authority).balance = 0 ∧
        ∃ first ∈ (acceptedBy chainId authority
          (start.state.getAccount authority).nonce auths).head?,
          EthLib.Cryptography.Hash.Keccak.keccak256 (delegationCode first) = EMPTY_CODE_HASH) →
      ∀ key, done.state.getStorage authority key = start.state.getStorage authority key) := by
  obtain ⟨hzero, hkeep⟩ := foldlM_storage_dichotomy h ⟨code, hcode, hdelegable⟩
  refine ⟨foldlM_applyAuthorization_authority h hcode hdelegable, fun hw => ?_, hkeep⟩
  refine ⟨hzero hw, ?_, fun ⟨key, hkey⟩ => ⟨key, by rw [hzero hw key]; exact Ne.symm hkey⟩⟩
  obtain ⟨-, -, -, first, hfirst, hh⟩ := hw
  refine ⟨first, hfirst, ?_⟩
  by_cases hnull : first.address = NULL_ADDRESS
  · exact .inl hnull
  · exact .inr ⟨hnull, hh⟩

end Contribution

#print axioms Contribution.result
private theorem consolidation_feePath :
    FeePathCode EthLib.Execution.Blocks.ConsolidationRequests.CODE 0xd3 17 410 96 :=
  EthLib.Execution.Blocks.ConsolidationRequests.feePathCode_CODE
end Contribution

#print axioms Contribution.result

open Lean in
partial def canonSize : Expr -> Nat
  | .app f a => 7 + canonSize f + canonSize a
  | .lam _ t b _ => 10 + canonSize t + canonSize b
  | .forallE _ t b _ => 10 + canonSize t + canonSize b
  | .letE _ t v b _ => 8 + canonSize t + canonSize v + canonSize b
  | .const n lv => n.toString.length + (if lv.isEmpty then 0 else 3 + lv.length * 4)
  | .bvar i => 1 + (toString i).length
  | .sort _ => 8
  | .lit (.natVal n) => (toString n).length
  | .lit (.strVal s) => s.length + 2
  | .proj n i e => 8 + n.toString.length + (toString i).length + canonSize e
  | .mdata _ e => canonSize e
  | _ => 4
open Lean Elab Command in
elab "#canon_size" n:ident : command => do
  let env <- getEnv
  match env.find? n.getId with
  | some info => logInfo m!"CANON_BYTES_APPROX {10 + canonSize info.type}"
  | none => logError m!"not found {n.getId}"
#canon_size Contribution.result
