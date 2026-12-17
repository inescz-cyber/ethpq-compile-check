import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# leanVM RMFE tables decode exactly in characteristic two

Closes the limitations of merged keccak-proving PR #273 (leanVM's pinned
RMFE_EMBED / RMFE_PROJECT 16-in-24 packing): "only the GF(2) statement is
proved here, and the lift to E, proved upstream, is not restated" and
"nonlinear decoders are not considered".  The pinned tables, read over an
arbitrary commutative ring R, decode coordinatewise products if and only
if (2 : R) = 0; hence they decode over every characteristic-two ring and
field (every extension of GF(2) included), and over GF(2) every decoder,
linear or not, agrees with the mask projection on every attainable
product.  Necessity is witnessed by two basis entries of the integer
coefficient table, 16 and 26, whose gcd forces 2 = 0.  Sufficiency is the
parity table of the 4096 integer coefficients, checked by one packed
base-8192 digit computation.
-/

open Finset Polynomial

namespace Contribution

/-- `RMFE_EMBED` from leanVM `crates/verifier/src/keccak.rs` L30-33, as
transcribed in merged PR #273: bit `u` of entry `i` is the coefficient of
`X^u` in the image of the `i`-th unit vector. -/
def embedTable : List Nat :=
  [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x4be6e,
   0x785246, 0x97cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770,
   0x187386, 0x818a16]

/-- `RMFE_PROJECT` from leanVM `crates/verifier/src/keccak.rs` L34-51, as
transcribed in merged PR #273: bit `c` of entry `j` says product
coefficient `c` enters the parity giving output coordinate `j`. -/
def projectTable : List Nat :=
  [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9,
   0x5cb972e5cb97, 0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690,
   0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750, 0xad0c9f715a1,
   0x64fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

def ebit (i u : Nat) : Bool := (embedTable.getD i 0).testBit u
def mbit (j c : Nat) : Bool := (projectTable.getD j 0).testBit c

/-- The image of the `i`-th unit vector, over any commutative ring. -/
noncomputable def basisPoly {R : Type} [CommRing R] (i : Nat) : Polynomial R :=
  ∑ u ∈ range 24, if ebit i u then monomial u 1 else 0

/-- The pinned embedding read over `R`. -/
noncomputable def embedR {R : Type} [CommRing R] (a : Fin 16 → R) : Polynomial R :=
  ∑ i : Fin 16, a i • basisPoly i.val

/-- The pinned mask projection read over `R`: output coordinate `j` is the
sum of the product coefficients selected by mask `j`. -/
def projectR {R : Type} [CommRing R] (p : Polynomial R) (j : Nat) : R :=
  ∑ c ∈ range 47, if mbit j c then p.coeff c else 0

/-- The tables decode over `R`: projecting the product of two embeddings
recovers the coordinatewise product. -/
def DecodesR (R : Type) [CommRing R] : Prop :=
  ∀ (a b : Fin 16 → R) (j : Fin 16),
    projectR (embedR a * embedR b) j.val = a j * b j

/-- Integer convolution coefficient: pairs `(u, v)`, `u + v = c`, with both
embedding bits set. -/
def convNat (i k c : Nat) : Nat :=
  ∑ u ∈ range 47, if ebit i u && decide (u ≤ c) && ebit k (c - u) then 1 else 0

/-- The integer coefficient table: output `j` of the projection of the
product of basis images `i` and `k`, computed over the integers. -/
def coeffNat (j i k : Nat) : Nat :=
  ∑ c ∈ range 47, if mbit j c then convNat i k c else 0

/-- Reversed mask polynomial: coefficient `b` is mask bit `46 - b`. -/
noncomputable def revPoly {R : Type} [CommRing R] (j : Nat) : Polynomial R :=
  ∑ b ∈ range 47, if mbit j (46 - b) then monomial b 1 else 0

def revCoeff (j b : Nat) : Nat :=
  if b < 47 then (if mbit j (46 - b) then 1 else 0) else 0

/-- Grouped coefficient of `basisPoly i * basisPoly k * revPoly j`. -/
def groupedCoeff (j i k t : Nat) : Nat :=
  ∑ x ∈ Finset.antidiagonal t, convNat i k x.1 * revCoeff j x.2

def spreadNat (i : Nat) : Nat :=
  ∑ u ∈ range 24, if ebit i u then 8192 ^ u else 0

def revNat (j : Nat) : Nat :=
  ∑ b ∈ range 47, if mbit j (46 - b) then 8192 ^ b else 0

/-- Base-8192 spreads of the embedding entries, for the packed parity
check.  Entry `i` is `spreadNat i`. -/
def spreadTable : List Nat := [124330809102446660538845562086928153890370947366817807621852090246348361619558434349057, 124345988056066785878918672175969131731084822332949107991821077727405948881574557655040, 124330809102672816966507599940431162363216521604703268745350361159644642488831438757888, 124345988055840601847641240443387989610455729763514271093046161435249522268941123059712, 124330810955120088339275093523380260422219286388957687644160351884473752977977771040768, 1852899611828336558509716902259726962076810031896496769027309516472773832089600, 27606985387212471964370497088536277495629266382701611834080520025677824, 124345988056066758268562880304180820967928608132879477763170682821196679687994165174272, 226156424292044570332123112149289185244194950207091604144787620050352734208, 1852673427797059126827352574022191326767073146354792884300650055996795370086400, 1852899611831706551843110732234060327812314886465387365734420835851288769986560, 15177100720513508366969672286389791348875863214938463308190925258725747671747788800, 124330809102672844570122582443369966457869683361073610162794060153833313180427336286208, 124345988055840629454627038981782468902700879300489592288603544470429381544850696962048, 1852899584221350759971328552949645264943534747703616428345691412589809873461248, 1018517988167243043134222844616115436669918800828971480038212323298085778387422694187474944]

/-- Base-8192 reversed masks.  Entry `j` is `revNat j`. -/
def revTable : List Nat := [1037378892220248239628101965922790287753111558060609224998914332422663202853227036599926762236775948572049471652825197295598787768852943826971718708528490921765295450850377380921344, 1037505540845839772803493017316505681513061882997498568085838873300751673516498093496105486050991157453574566204363815925472502673964511760536237292182321771590929109188901416738817, 1037378892222135220868634380632630105552497354144718125979660379671672953964090315491841727952289097779717151716160855072128969438810894814089767104299308388513470616781079231602688, 1037505540843952561246692533629900039017376425401844306187135862828416847090607177619362616371901401162929269722256556768128387098657898983517437712346337841315885516177723453603840, 1037378892222135451213017228845454840147211549751945082914379131918172155104240026155584817099687311854954919094526308671927977347483255444462975607051402940213008221768472969879553, 1037505540843952791562960603025659861524382246275077948468255845545775745630837426582792786797323855661201915927989474611354735540967672971558121717539204748129337494702894880915457, 1037378892220248239656220177138736411874688039627889268003660497254795547669015874971414554393295199773706413619124512882052346005582544679374706969953982101640936562037439122644993, 1037505540845839772775371373282786641004170221370206369117266961816772393288581106978169675582181655869795202318932892955176130085519184464019982479140930783033678685052290562260993, 230344386281030648803954536999158112294880582304828168730942163939227993346205705843973668587923993284227549075288890182885279837597623745541251982844409788200132609, 1037378892220248239656220177557679269200642922404844442206601116974473825228061410438170944119082553248240605249687645443148155470535211603439970264822893340573916516238993622310912, 1037505540845839772775371373701780632572141332695363612934048335497736855899236355525438157570707007865167529794887204797014399919876047413207337716305027830168471738664153203605504, 230344389713010536018176936707974899365370139048432618494643190482896337979855705507357766425497175224724420212181137624827916749163744614880223767663544249463341056, 1037378892220248239656220177557730409685394105965577694257779070080583167795790835403229047103207795516818809387304206570172548452209884958243662621696973181165723674664823689314304, 1037505540845839772775371373701729485843893048513999980347870336688729487898588365312341337332600545622870180700478304767775807974302851466686316631390189321714870949671714548613120, 230344389713429478869258632437501700168619930893680352809482639796652317625809690171550414720852043977308247518060061747379764536676206669008308009487944158355128321, 1]

/-- Packed parity check of all 4096 integer coefficients: the base-8192
digit at position 46 of `spread i * spread k * rev j` is `coeffNat j i k`
(no digit carries, since every grouped coefficient is below 8192), and its
parity is the Kronecker delta. -/
def checkAll : Bool :=
  (List.range 16).all fun j => (List.range 16).all fun i =>
    (List.range 16).all fun k =>
      (((spreadTable.getD i 0 * spreadTable.getD k 0 * revTable.getD j 0)
        >>> 598) % 8192) % 2 == (if i == j && k == j then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkAll_true : checkAll = true := by decide

theorem embed_lt : ∀ i < 16, embedTable.getD i 0 < 2 ^ 24 := by decide

theorem spreadTable_eq : ∀ i < 16, spreadTable.getD i 0 = spreadNat i := by
  decide

theorem revTable_eq : ∀ j < 16, revTable.getD j 0 = revNat j := by decide

theorem ebit_eq_false {i u : Nat} (hi : i < 16) (hu : 24 ≤ u) :
    ebit i u = false := by
  apply Nat.testBit_eq_false_of_lt
  calc embedTable.getD i 0 < 2 ^ 24 := embed_lt i hi
    _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu

theorem basisPoly_coeff {R : Type} [CommRing R] {i : Nat} (hi : i < 16)
    (c : Nat) : (basisPoly (R := R) i).coeff c = if ebit i c then 1 else 0 := by
  unfold basisPoly
  rw [finsetSum_coeff]
  by_cases hc : c < 24
  · rw [Finset.sum_eq_single c]
    · by_cases h : ebit i c <;> simp [h]
    · intro u _ hu
      by_cases h : ebit i u <;> simp [h, coeff_monomial, Ne.symm hu]
    · intro h
      exact absurd (Finset.mem_range.mpr hc) h
  · rw [ebit_eq_false hi (by omega : 24 ≤ c)]
    simp only [Bool.false_eq_true, ite_false]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_range] at hu
    by_cases h : ebit i u <;> simp [h, coeff_monomial, show u ≠ c by omega]

theorem revPoly_coeff {R : Type} [CommRing R] (j b : Nat) :
    (revPoly (R := R) j).coeff b = (revCoeff j b : R) := by
  unfold revPoly revCoeff
  rw [finsetSum_coeff]
  by_cases hb : b < 47
  · rw [if_pos hb, Finset.sum_eq_single b]
    · by_cases h : mbit j (46 - b) <;> simp [h]
    · intro u _ hu
      by_cases h : mbit j (46 - u) <;> simp [h, coeff_monomial, Ne.symm hu]
    · intro h
      exact absurd (Finset.mem_range.mpr hb) h
  · rw [if_neg hb]
    simp only [Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_range] at hu
    by_cases h : mbit j (46 - u) <;> simp [h, coeff_monomial, show u ≠ b by omega]

theorem projectR_sum {R : Type} [CommRing R] {ι : Type} (s : Finset ι)
    (f : ι → Polynomial R) (j : Nat) :
    projectR (∑ x ∈ s, f x) j = ∑ x ∈ s, projectR (f x) j := by
  unfold projectR
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : mbit j c = true
  · simp [h, finsetSum_coeff]
  · simp [h]

theorem projectR_smul {R : Type} [CommRing R] (t : R) (p : Polynomial R)
    (j : Nat) : projectR (t • p) j = t * projectR p j := by
  unfold projectR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : mbit j c <;> simp [h, Polynomial.coeff_smul]

theorem convNat_cast {R : Type} [CommRing R] {i k : Nat} (hi : i < 16)
    (hk : k < 16) (c : Nat) (hc : c < 47) :
    (convNat i k c : R) = (basisPoly (R := R) i * basisPoly k).coeff c := by
  have hterm : ∀ u : Nat, u ≤ c →
      (if ebit i u && decide (u ≤ c) && ebit k (c - u) then (1 : R) else 0)
        = (basisPoly (R := R) i).coeff u * (basisPoly k).coeff (c - u) := by
    intro u hu
    rw [basisPoly_coeff hi, basisPoly_coeff hk]
    by_cases h1 : ebit i u = true <;> by_cases h2 : ebit k (c - u) = true <;>
      simp [h1, h2, hu]
  unfold convNat
  rw [Nat.cast_sum]
  have step1 : (∑ u ∈ range 47,
        ((if ebit i u && decide (u ≤ c) && ebit k (c - u) then 1 else 0 : Nat) : R))
      = ∑ u ∈ range (c + 1),
          ((if ebit i u && decide (u ≤ c) && ebit k (c - u) then 1 else 0 : Nat) : R) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : c + 1 ≤ 47))
    intro u hu hnot
    rw [Finset.mem_range] at hu hnot
    simp [show ¬ u ≤ c by omega]
  have step2 : (∑ u ∈ range (c + 1),
        ((if ebit i u && decide (u ≤ c) && ebit k (c - u) then 1 else 0 : Nat) : R))
      = ∑ u ∈ range (c + 1),
          (basisPoly (R := R) i).coeff u * (basisPoly k).coeff (c - u) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    have hcast : ((if ebit i u && decide (u ≤ c) && ebit k (c - u)
          then 1 else 0 : Nat) : R)
        = if ebit i u && decide (u ≤ c) && ebit k (c - u)
          then (1 : R) else 0 := by
      by_cases h : ebit i u && decide (u ≤ c) && ebit k (c - u) <;> simp [h]
    rw [hcast]
    exact hterm u (by omega)
  have step3 : (∑ u ∈ range (c + 1),
        (basisPoly (R := R) i).coeff u * (basisPoly k).coeff (c - u))
      = (basisPoly (R := R) i * basisPoly k).coeff c := by
    have hanti : (∑ u ∈ range (c + 1),
          (basisPoly (R := R) i).coeff u * (basisPoly k).coeff (c - u))
        = ∑ x ∈ Finset.antidiagonal c,
          (basisPoly (R := R) i).coeff x.1 * (basisPoly k).coeff x.2 :=
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u v => (basisPoly (R := R) i).coeff u
          * (basisPoly k).coeff v) c).symm
    exact hanti.trans (coeff_mul (p := basisPoly (R := R) i)
      (q := basisPoly k) (n := c)).symm
  exact step1.trans (step2.trans step3)

theorem project_basis {R : Type} [CommRing R] {i k : Nat} (hi : i < 16)
    (hk : k < 16) (j : Nat) :
    projectR (basisPoly (R := R) i * basisPoly k) j = (coeffNat j i k : R) := by
  unfold projectR coeffNat
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  by_cases h : mbit j c = true
  · simp only [h, ite_true]
    exact (convNat_cast hi hk c hc).symm
  · simp [h]

theorem embed_expand {R : Type} [CommRing R] (a b : Fin 16 → R) (j : Nat) :
    projectR (embedR a * embedR b) j =
      ∑ i : Fin 16, ∑ k : Fin 16, a i * b k * (coeffNat j i.val k.val : R) := by
  unfold embedR
  rw [Finset.sum_mul_sum, projectR_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [projectR_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hterm : (a i • basisPoly (R := R) i.val) * (b k • basisPoly k.val)
      = (a i * b k) • (basisPoly i.val * basisPoly k.val) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hterm, projectR_smul, project_basis i.isLt k.isLt]

/-- Base-`B` digit extraction from a digit expansion with no carries. -/
theorem digit_extract {F : Nat → Nat} {B m n N : Nat} (hB : 0 < B)
    (hmn : m < n) (hF : ∀ t < n, F t < B)
    (hN : N = ∑ t ∈ range n, F t * B ^ t) :
    (N / B ^ m) % B = F m := by
  have hbound : ∀ m, (∀ t < m, F t < B) → ∑ t ∈ range m, F t * B ^ t < B ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [hB]
    | succ m ih =>
      intro h
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 : F m * B ^ m ≤ (B - 1) * B ^ m :=
        Nat.mul_le_mul_right _ (by have := h m (by omega); omega)
      have h3 : B ^ m + (B - 1) * B ^ m = B ^ m * B := by
        cases B with
        | zero => simp at hB
        | succ n => simp [Nat.succ_mul]; ring
      omega
  set A := ∑ t ∈ range m, F t * B ^ t with hA
  set C := ∑ s ∈ range (n - m - 1), F (m + 1 + s) * B ^ s with hC
  have hdecomp : N = A + B ^ m * (F m + B * C) := by
    rw [hN, ← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ n by omega),
      Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
    have hlen : n - (m + 1) = n - m - 1 := by omega
    rw [hlen]
    have hfactor : (∑ s ∈ range (n - m - 1), F (m + 1 + s) * B ^ (m + 1 + s))
        = B ^ m * (B * C) := by
      rw [hC, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_add, pow_succ]
      ring
    rw [hfactor]
    ring
  have hA' : A < B ^ m := hbound m (fun t ht => hF t (by omega))
  have hdiv : N / B ^ m = F m + B * C := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (pow_pos hB m),
      Nat.div_eq_of_lt hA', zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF m hmn)]

theorem convNat_le (i k c : Nat) : convNat i k c ≤ 47 := by
  unfold convNat
  calc ∑ u ∈ range 47, (if ebit i u && decide (u ≤ c) && ebit k (c - u)
          then 1 else 0)
      ≤ ∑ _u ∈ range 47, 1 :=
        Finset.sum_le_sum fun u _ => by split <;> simp
    _ = 47 := by simp

theorem groupedCoeff_lt (j i k t : Nat) (ht : t < 94) :
    groupedCoeff j i k t < 8192 := by
  unfold groupedCoeff
  calc ∑ x ∈ Finset.antidiagonal t, convNat i k x.1 * revCoeff j x.2
      ≤ ∑ _x ∈ Finset.antidiagonal t, 47 := by
        apply Finset.sum_le_sum
        intro x _
        have h1 := convNat_le i k x.1
        have h2 : revCoeff j x.2 ≤ 1 := by
          unfold revCoeff; split_ifs <;> simp
        calc convNat i k x.1 * revCoeff j x.2
            ≤ 47 * 1 := Nat.mul_le_mul h1 h2
          _ = 47 := by ring
    _ = (t + 1) * 47 := by simp [Finset.Nat.card_antidiagonal]
    _ < 8192 := by omega

theorem groupedCoeff_46 (j i k : Nat) : groupedCoeff j i k 46 = coeffNat j i k := by
  unfold groupedCoeff coeffNat
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => convNat i k a * revCoeff j b) 46]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_range] at ha
  unfold revCoeff
  have h1 : 46 - a < 47 := by omega
  have h2 : 46 - (46 - a) = a := by omega
  rw [if_pos h1, h2]
  by_cases h : mbit j a <;> simp [h]

theorem basisPoly_natDegree_le {R : Type} [CommRing R] (i : Nat) :
    (basisPoly (R := R) i).natDegree ≤ 23 := by
  unfold basisPoly
  apply natDegree_sum_le_of_forall_le _
  intro u hu
  rw [Finset.mem_range] at hu
  by_cases h : ebit i u
  · rw [if_pos h]
    exact le_trans (natDegree_monomial_le (1 : R)) (by omega)
  · rw [if_neg h]; simp

theorem revPoly_natDegree_le {R : Type} [CommRing R] (j : Nat) :
    (revPoly (R := R) j).natDegree ≤ 46 := by
  unfold revPoly
  apply natDegree_sum_le_of_forall_le _
  intro b hb
  rw [Finset.mem_range] at hb
  by_cases h : mbit j (46 - b)
  · rw [if_pos h]
    exact le_trans (natDegree_monomial_le (1 : R)) (by omega)
  · rw [if_neg h]; simp

theorem eval_basisPoly (i : Nat) :
    (basisPoly (R := Int) i).eval 8192 = (spreadNat i : Int) := by
  unfold basisPoly spreadNat
  rw [eval_finsetSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : ebit i u <;> simp [h]

theorem eval_revPoly (j : Nat) :
    (revPoly (R := Int) j).eval 8192 = (revNat j : Int) := by
  unfold revPoly revNat
  rw [eval_finsetSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : mbit j (46 - b) <;> simp [h]

theorem coeffNat_eq_packed {j i k : Nat} (hj : j < 16) (hi : i < 16)
    (hk : k < 16) :
    coeffNat j i k =
      ((spreadTable.getD i 0 * spreadTable.getD k 0 * revTable.getD j 0)
        >>> 598) % 8192 := by
  have hshift : ∀ N : Nat, N >>> 598 = N / 8192 ^ 46 := by
    intro N
    rw [Nat.shiftRight_eq_div_pow, show (8192 : Nat) = 2 ^ 13 by norm_num,
      ← pow_mul]
  rw [hshift, spreadTable_eq i hi, spreadTable_eq k hk, revTable_eq j hj]
  have hcoeff : ∀ t, ((basisPoly (R := Int) i * basisPoly k) * revPoly j).coeff t
      = (groupedCoeff j i k t : Int) := by
    intro t
    rw [coeff_mul]
    unfold groupedCoeff
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have ha : x.1 < 47 ∨ 47 ≤ x.1 := by omega
    rw [revPoly_coeff, Nat.cast_mul]
    congr 1
    by_cases h1 : x.1 < 47
    · exact (convNat_cast hi hk x.1 h1).symm
    · -- convNat vanishes at `x.1 ≥ 47`: both embedding bits cannot be set.
      have hconv : convNat i k x.1 = 0 := by
        unfold convNat
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.mem_range] at hu
        by_cases h2 : ebit i u
        · have hu24 : u < 24 := by
            by_contra hcon
            rw [ebit_eq_false hi (by omega : 24 ≤ u)] at h2
            exact absurd h2 (by simp)
          have h3 : ebit k (x.1 - u) = false :=
            ebit_eq_false hk (by omega : 24 ≤ x.1 - u)
          simp [h3]
        · simp [h2]
      rw [hconv]
      simp only [Nat.cast_zero, zero_mul]
      -- the polynomial coefficient also vanishes there
      have : (basisPoly (R := Int) i * basisPoly k).coeff x.1 = 0 :=
        coeff_eq_zero_of_natDegree_lt (by
          have hdeg := natDegree_mul_le (p := basisPoly (R := Int) i) (q := basisPoly k)
          have h1 := basisPoly_natDegree_le (R := Int) i
          have h2 := basisPoly_natDegree_le (R := Int) k
          omega)
      exact this
  have hdeg : ((basisPoly (R := Int) i * basisPoly k) * revPoly j).natDegree
      < 94 := by
    have h1 := natDegree_mul_le (p := basisPoly (R := Int) i * basisPoly k)
      (q := revPoly (R := Int) j)
    have h2 := natDegree_mul_le (p := basisPoly (R := Int) i)
      (q := basisPoly k)
    have h3 := basisPoly_natDegree_le (R := Int) i
    have h4 := basisPoly_natDegree_le (R := Int) k
    have h5 := revPoly_natDegree_le (R := Int) j
    omega
  have heval : ((spreadNat i * spreadNat k * revNat j : Nat) : Int)
      = ((∑ t ∈ range 94, groupedCoeff j i k t * 8192 ^ t : Nat) : Int) := by
    rw [Nat.cast_sum]
    have h := eval_eq_sum_range' hdeg (8192 : Int)
    rw [eval_mul, eval_mul, eval_basisPoly, eval_basisPoly, eval_revPoly] at h
    have h2 : ((spreadNat i * spreadNat k * revNat j : Nat) : Int)
        = ∑ t ∈ range 94,
            ((basisPoly (R := Int) i * basisPoly k) * revPoly j).coeff t
              * 8192 ^ t := by
      push_cast
      exact h
    rw [h2]
    apply Finset.sum_congr rfl
    intro t _
    rw [hcoeff t]
    push_cast
    ring
  have hN : spreadNat i * spreadNat k * revNat j
      = ∑ t ∈ range 94, groupedCoeff j i k t * 8192 ^ t :=
    Nat.cast_injective heval
  have hdigit := digit_extract (F := groupedCoeff j i k) (B := 8192)
    (m := 46) (n := 94) (by norm_num) (by norm_num)
    (fun t ht => groupedCoeff_lt j i k t ht) hN
  rw [groupedCoeff_46] at hdigit
  exact hdigit.symm

theorem coeffNat_parity {j i k : Nat} (hj : j < 16) (hi : i < 16)
    (hk : k < 16) :
    coeffNat j i k % 2 = if i = j ∧ k = j then 1 else 0 := by
  rw [coeffNat_eq_packed hj hi hk]
  have h := checkAll_true
  unfold checkAll at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.mpr hj)
  rw [List.all_eq_true] at h1
  have h2 := h1 i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_range.mpr hk)
  simp only [beq_iff_eq] at h3
  rw [h3]
  by_cases h4 : i = j ∧ k = j <;> simp [h4]

theorem coeffNat_cast_of_char_two {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    {j i k : Nat} (hj : j < 16) (hi : i < 16) (hk : k < 16) :
    (coeffNat j i k : R) = if i = j ∧ k = j then 1 else 0 := by
  have hpar := coeffNat_parity hj hi hk
  have hdecomp : coeffNat j i k = 2 * (coeffNat j i k / 2) + coeffNat j i k % 2 :=
    (Nat.div_add_mod _ _).symm
  rw [hdecomp, hpar]
  push_cast
  rw [h2]
  simp

theorem decode_of_char_two {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    DecodesR R := by
  intro a b j
  rw [embed_expand]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [coeffNat_cast_of_char_two h2 j.isLt j.isLt j.isLt]
      simp
    · intro k _ hk
      rw [coeffNat_cast_of_char_two h2 j.isLt j.isLt k.isLt,
        if_neg (show ¬ (j.val = j.val ∧ k.val = j.val) from
          fun h => hk (Fin.ext h.2))]
      simp
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k _
    rw [coeffNat_cast_of_char_two h2 j.isLt i.isLt k.isLt,
      if_neg (show ¬ (i.val = j.val ∧ k.val = j.val) from
        fun h => hi (Fin.ext h.1))]
    simp
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem embed_single {R : Type} [CommRing R] (i : Fin 16) :
    embedR (Pi.single i (1 : R)) = basisPoly i.val := by
  unfold embedR
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coeffNat_2_0_0 : coeffNat 2 0 0 = 16 := by
  rw [coeffNat_eq_packed (by norm_num) (by norm_num) (by norm_num)]
  decide

theorem coeffNat_7_0_15 : coeffNat 7 0 15 = 26 := by
  rw [coeffNat_eq_packed (by norm_num) (by norm_num) (by norm_num)]
  decide

theorem char_two_of_decode {R : Type} [CommRing R] (h : DecodesR R) :
    (2 : R) = 0 := by
  have h16 : (16 : R) = 0 := by
    have h1 := h (Pi.single 0 1) (Pi.single 0 1) 2
    simp only [embed_single] at h1
    have h2 : projectR (basisPoly (R := R) (0 : Fin 16).val
        * basisPoly (0 : Fin 16).val) (2 : Fin 16).val = 16 := by
      have h3 := project_basis (R := R) (i := 0) (k := 0) (by norm_num)
        (by norm_num) 2
      rw [coeffNat_2_0_0] at h3
      exact h3
    rw [h2] at h1
    simpa [Pi.single_apply] using h1
  have h26 : (26 : R) = 0 := by
    have h1 := h (Pi.single 0 1) (Pi.single 15 1) 7
    simp only [embed_single] at h1
    have h2 : projectR (basisPoly (R := R) (0 : Fin 16).val
        * basisPoly (15 : Fin 16).val) (7 : Fin 16).val = 26 := by
      have h3 := project_basis (R := R) (i := 0) (k := 15) (by norm_num)
        (by norm_num) 7
      rw [coeffNat_7_0_15] at h3
      exact h3
    rw [h2] at h1
    simpa [Pi.single_apply] using h1
  linear_combination 5 * h16 - 3 * h26

/-- Exact frontier of the pinned leanVM RMFE tables: they decode over a
commutative ring `R` if and only if `R` has characteristic two, and over
GF(2) every decoder whatsoever agrees with the mask projection on every
attainable product. -/
theorem result :
    (∀ (R : Type) [CommRing R], DecodesR R ↔ (2 : R) = 0) ∧
    (∀ D : (Fin 47 → ZMod 2) → (Fin 16 → ZMod 2),
      (∀ a b : Fin 16 → ZMod 2,
        D (fun c => (embedR a * embedR b).coeff c.val)
          = fun j => a j * b j) →
      ∀ a b : Fin 16 → ZMod 2,
        D (fun c => (embedR a * embedR b).coeff c.val)
          = fun j => projectR (embedR a * embedR b) j.val) := by
  constructor
  · intro R _
    exact ⟨char_two_of_decode, decode_of_char_two⟩
  · intro D hD a b
    rw [hD a b]
    funext j
    exact (decode_of_char_two (R := ZMod 2) (by decide) a b j).symm

end Contribution

#print axioms Contribution.result
