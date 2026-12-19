import QuantumFoundations.Oracle.Unitary

namespace Contribution

open Quantum

/-- **Exact fiber frontier for the pinned QuantumFoundations oracle query.**
Upstream `QuantumFoundations.Oracle.Unitary` (pin 5ecbeec2) proves only the
sufficient direction: on operators supported on query inputs in `S`,
conjugation by `oracleUnitary H` depends only on `H` restricted to `S`
(`conj_oracleUnitary_congr`, `post_oracleQuery_congr`). It does not classify
the fiber of `H ↦ oracleUnitary H` or `H ↦ oracleQuery H`, nor whether the
EqOn hypothesis is also necessary. This record proves, for finite `X`, `Y`
with `Y` an additive commutative group (the QROM query register of Summit
T1.4 reusable library territory):
1. `oracleUnitary H = oracleUnitary H'` iff `H = H'`: the oracle unitary
   determines the queried function exactly, no two distinct functions
   share a query unitary.
2. `oracleQuery H = oracleQuery H'` iff `H = H'`: same for the query as a
   lossless quantum computation.
3. For every set `S` of query inputs, conjugation by the two oracle
   unitaries agrees on every operator supported on `S` iff `H` and `H'`
   agree on `S`: the upstream congruence hypothesis is exact, and a single
   supported basis state at any disagreement point distinguishes them.
4. Trace census: `trace (oracleUnitary H)` equals the number of inputs
   with `H x = 0` times `|Y|`, so the trace counts exactly the zero fiber
   of `H` with multiplicity `|Y|`. -/
theorem result
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] (H H' : X → Y) :
    (oracleUnitary H = oracleUnitary H' ↔ H = H') ∧
    (oracleQuery H = oracleQuery H' ↔ H = H') ∧
    (∀ S : Set X,
      (∀ ρ : Matrix (X × Y) (X × Y) ℂ, QuerySupportedOn Prod.fst S ρ →
        MatrixMap.conj (oracleUnitary H) ρ =
          MatrixMap.conj (oracleUnitary H') ρ) ↔ Set.EqOn H H' S) ∧
    (oracleUnitary H).trace =
      ((Finset.univ.filter fun x => H x = 0).card * Fintype.card Y : ℂ) := by
  have hinj : oracleUnitary H = oracleUnitary H' → H = H' := by
    intro h
    funext x
    by_contra hne
    have hentry := congrFun (congrFun h (x, H x)) (x, 0)
    rw [oracleUnitary_apply, oracleUnitary_apply] at hentry
    simp only [zero_add] at hentry
    rw [if_pos rfl, if_neg] at hentry
    · exact one_ne_zero hentry
    · intro hcon
      exact hne (Prod.ext_iff.mp hcon).2
  refine ⟨⟨hinj, fun h => by rw [h]⟩, ⟨?_, fun h => by rw [h]⟩, ?_, ?_⟩
  · intro h
    funext x
    by_contra hne
    have hpost := congrArg (fun q : SubInstrument (X × Y) (X × Y) Unit =>
      q.post (SubState.basis (x, 0)) ()) h
    rw [post_oracleQuery_basis, post_oracleQuery_basis] at hpost
    simp only [zero_add] at hpost
    have hmat := congrArg SubState.matrix hpost
    rw [SubState.matrix_basis, SubState.matrix_basis] at hmat
    have hentry := congrFun (congrFun hmat (x, H x)) (x, H x)
    rw [Matrix.single_apply, Matrix.single_apply] at hentry
    simp only [and_self] at hentry
    rw [if_pos rfl, if_neg] at hentry
    · exact one_ne_zero hentry
    · intro hcon
      exact hne (Prod.ext_iff.mp hcon).2
  · intro S
    constructor
    · intro h x hx
      by_contra hne
      have hρ := h (Matrix.single (x, 0) (x, 0) 1)
        (querySupportedOn_single hx)
      have hentry := congrFun (congrFun hρ (x, H x)) (x, H x)
      rw [conj_oracleUnitary_apply, conj_oracleUnitary_apply] at hentry
      simp only [add_sub_cancel_right] at hentry
      rw [Matrix.single_apply, Matrix.single_apply] at hentry
      simp only [and_self] at hentry
      rw [if_pos rfl, if_neg] at hentry
      · exact one_ne_zero hentry
      · intro hcon
        have h2 := (Prod.ext_iff.mp hcon).2
        have heq : H x = H' x := by
          have h3 := congrArg (· + H' x) h2
          simpa using h3
        exact hne heq
    · intro hEq ρ hρ
      exact conj_oracleUnitary_congr hEq hρ
  · rw [Matrix.trace]
    simp only [Matrix.diag, oracleUnitary_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, (∑ y : Y,
        (if (x, y) = (x, y + H x) then (1 : ℂ) else 0)) =
        if H x = 0 then (Fintype.card Y : ℂ) else 0 := by
      intro x
      by_cases hx : H x = 0
      · rw [if_pos hx]
        simp [hx]
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro y _
        rw [if_neg]
        intro hcon
        have h2 := (Prod.ext_iff.mp hcon).2
        apply hx
        have h3 := congrArg (· - y) h2
        simpa using h3.symm
    rw [Finset.sum_congr rfl fun x _ => hinner x]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

#print axioms Contribution.result
