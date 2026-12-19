import VCVio.OracleComp.Constructions.UniformPreimage

namespace Contribution

open OracleComp OracleComp.UniformPreimage
open scoped ENNReal

/-- Pointwise law of the uniform law on a finite type, in inverse-card form. -/
private theorem uniform_apply {B : Type} [Fintype B] [SampleableType B] (b : B) :
    Pr{let x ← $ᵗ B}[x = b] = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  letI : MeasurableSpace B := ⊤
  rw [prEvent_eq_evalDist_singleton,
    SampleableType.evalDist_uniformSample_singleton]

/-- The cardinality of `B` is the sum of the fiber cardinalities of any
map `ψ : B → A` between finite types. -/
private theorem card_eq_sum_fiber {A B : Type} [DecidableEq A] [Fintype A]
    [Fintype B] (ψ : B → A) :
    Fintype.card B = ∑ a, Fintype.card (Preimage ψ a) := by
  rw [Fintype.card]
  rw [Finset.card_eq_sum_card_fiberwise (fun b _ => Finset.mem_univ (ψ b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fintype.card_subtype]

/-- **Regular-fiber frontier for uniform preimage resampling.**

Upstream `VCVio.OracleComp.Constructions.UniformPreimage` proves that
resampling a uniform preimage of a uniformly chosen output is exactly as
far from uniform as the pushforward law is
(`discreteTVDist_bind_sampleUniformPreimage_uniform_eq_discreteTVDist_map`),
and gives the pointwise mass `1 / (|A| · |fiber|)`
(`bind_sampleUniformPreimage_uniform_apply`). It does not classify when
that distance vanishes, nor the guessing probability of the resampled
law. For a surjection `ψ : B → A` between finite types — the
digest-to-index / codeword map of a WOTS+C or FORS signer grinding for a
target index — this record proves the exact frontier:

1. The total variation distance between the resampled law and the
   uniform law on `B` is zero if and only if every fiber of `ψ` has the
   same cardinality (regular fibers). Any irregularity is a genuine
   bias paid by the grinding signer.
2. The guessing probability is attained exactly at a smallest fiber:
   some output in a minimum-cardinality fiber has mass
   `1 / (|A| · min fiber)`, every output has mass at most that, that
   mass is at least the uniform guessing mass `1 / |B|`, and equality
   with the uniform mass holds only for regular fibers.
3. Dually, the minimum output mass is attained exactly at a largest
   fiber, with mass `1 / (|A| · max fiber)`, at most the uniform mass. -/
theorem result {A B : Type} [DecidableEq A] [Fintype A] [Fintype B]
    [SampleableType A] [SampleableType B] [Nonempty A]
    (ψ : B → A) (hψ : Function.Surjective ψ) :
    (discreteTVDist
        ($ᵗ A >>= fun a => sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))
        ($ᵗ B) = 0 ↔
      ∀ a a', Fintype.card (Preimage ψ a) = Fintype.card (Preimage ψ a')) ∧
    (∃ a₀ b₀, ψ b₀ = a₀ ∧
      (∀ a, Fintype.card (Preimage ψ a₀) ≤ Fintype.card (Preimage ψ a)) ∧
      Pr{let x ← ($ᵗ A >>= fun a =>
        sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₀]
        = (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₀) : ℝ≥0∞)⁻¹ ∧
      (∀ b, Pr{let x ← ($ᵗ A >>= fun a =>
        sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b] ≤
        Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₀]) ∧
      (Fintype.card B : ℝ≥0∞)⁻¹ ≤
        Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₀] ∧
      (Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₀]
          = (Fintype.card B : ℝ≥0∞)⁻¹ →
        ∀ a a', Fintype.card (Preimage ψ a) =
          Fintype.card (Preimage ψ a'))) ∧
    (∃ a₁ b₁, ψ b₁ = a₁ ∧
      (∀ a, Fintype.card (Preimage ψ a) ≤ Fintype.card (Preimage ψ a₁)) ∧
      Pr{let x ← ($ᵗ A >>= fun a =>
        sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₁]
        = (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₁) : ℝ≥0∞)⁻¹ ∧
      (∀ b, Pr{let x ← ($ᵗ A >>= fun a =>
        sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₁] ≤
        Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b]) ∧
      Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₁] ≤
        (Fintype.card B : ℝ≥0∞)⁻¹) := by
  classical
  -- Pointwise masses, as reals and as extended nonnegatives.
  have hpoint : ∀ b : B,
      Pr{let x ← ($ᵗ A >>= fun a =>
        sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b]
        = (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ (ψ b)) : ℝ≥0∞)⁻¹ :=
    fun b => bind_sampleUniformPreimage_uniform_apply ψ hψ b
  have hcardA : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos
  have hfiber_pos : ∀ a : A, 0 < Fintype.card (Preimage ψ a) := by
    intro a
    have : Nonempty (Preimage ψ a) := preimage_nonempty ψ hψ a
    exact Fintype.card_pos
  have hsum_fiber : Fintype.card B = ∑ a, Fintype.card (Preimage ψ a) :=
    card_eq_sum_fiber ψ
  refine ⟨?_, ?_, ?_⟩
  · -- (1) TV = 0 iff regular fibers.
    rw [discreteTVDist.eq_half_sum_abs]
    have hterm : ∀ b : B,
        |(Pr{let x ← ($ᵗ A >>= fun a =>
            sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b]).toReal
          - (Pr{let x ← $ᵗ B}[x = b]).toReal|
        = |(Fintype.card A : ℝ)⁻¹ *
              (Fintype.card (Preimage ψ (ψ b)) : ℝ)⁻¹
            - (Fintype.card B : ℝ)⁻¹| := by
      intro b
      rw [hpoint b, uniform_apply b]
      simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [Finset.sum_congr rfl fun b _ => hterm b]
    constructor
    · intro hTV a a'
      have hsum : (∑ b, |(Fintype.card A : ℝ)⁻¹ *
              (Fintype.card (Preimage ψ (ψ b)) : ℝ)⁻¹
            - (Fintype.card B : ℝ)⁻¹|) = 0 := by
        have := div_eq_zero_iff.mp hTV
        rcases this with h | h
        · exact h
        · norm_num at h
      have heach : ∀ b : B, (Fintype.card A : ℝ)⁻¹ *
            (Fintype.card (Preimage ψ (ψ b)) : ℝ)⁻¹
          = (Fintype.card B : ℝ)⁻¹ := by
        intro b
        have hb := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ => abs_nonneg _)).mp hsum b (Finset.mem_univ b)
        have := abs_eq_zero.mp hb
        exact sub_eq_zero.mp this
      obtain ⟨b, hb⟩ := hψ a
      obtain ⟨b', hb'⟩ := hψ a'
      have h1 := heach b
      have h2 := heach b'
      rw [hb] at h1
      rw [hb'] at h2
      have hinv : (Fintype.card (Preimage ψ a) : ℝ)⁻¹
          = (Fintype.card (Preimage ψ a') : ℝ)⁻¹ := by
        have hne : (Fintype.card A : ℝ)⁻¹ ≠ 0 :=
          inv_ne_zero hcardA.ne'
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      have hreal : (Fintype.card (Preimage ψ a) : ℝ)
          = Fintype.card (Preimage ψ a') :=
        inv_injective hinv
      exact_mod_cast hreal
    · intro hreg
      have hB : Fintype.card B
          = Fintype.card A * Fintype.card (Preimage ψ (Classical.arbitrary A)) := by
        rw [hsum_fiber, Finset.sum_congr rfl
          (fun a _ => hreg a (Classical.arbitrary A)),
          Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hzero : ∀ b : B, |(Fintype.card A : ℝ)⁻¹ *
              (Fintype.card (Preimage ψ (ψ b)) : ℝ)⁻¹
            - (Fintype.card B : ℝ)⁻¹| = 0 := by
        intro b
        rw [hreg (ψ b) (Classical.arbitrary A), hB]
        have hc : (Fintype.card (Preimage ψ (Classical.arbitrary A)) : ℝ) ≠ 0 := by
          exact_mod_cast (hfiber_pos _).ne'
        rw [Nat.cast_mul, mul_inv]
        simp [mul_comm]
      rw [Finset.sum_congr rfl fun b _ => hzero b]
      simp
  · -- (2) Guessing probability attained at a smallest fiber.
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ
      (fun a => Fintype.card (Preimage ψ a))
      (Finset.univ_nonempty)
    obtain ⟨b₀, hb₀⟩ := hψ a₀
    have hmin : ∀ a, Fintype.card (Preimage ψ a₀)
        ≤ Fintype.card (Preimage ψ a) :=
      fun a => ha₀ a (Finset.mem_univ a)
    have hmass : Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₀]
        = (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₀) : ℝ≥0∞)⁻¹ := by
      rw [hpoint b₀, hb₀]
    refine ⟨a₀, b₀, hb₀, hmin, hmass, ?_, ?_, ?_⟩
    · intro b
      rw [hpoint b, hmass]
      exact mul_le_mul le_rfl (ENNReal.inv_le_inv.mpr
        (by exact_mod_cast hmin (ψ b) :
          (Fintype.card (Preimage ψ a₀) : ℝ≥0∞)
            ≤ Fintype.card (Preimage ψ (ψ b)))) (zero_le ((Fintype.card A : ℝ≥0∞)⁻¹))
    · have hle : Fintype.card A * Fintype.card (Preimage ψ a₀)
          ≤ Fintype.card B := by
        rw [hsum_fiber]
        calc Fintype.card A * Fintype.card (Preimage ψ a₀)
            = ∑ _a : A, Fintype.card (Preimage ψ a₀) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ a, Fintype.card (Preimage ψ a) :=
              Finset.sum_le_sum fun a _ => hmin a
      have hprod : (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₀) : ℝ≥0∞)⁻¹
          = ((Fintype.card A * Fintype.card (Preimage ψ a₀) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
          (Or.inr (Nat.cast_ne_zero.mpr (hfiber_pos _).ne'))]
      rw [hmass, hprod]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hle)
    · intro heq a a'
      have hprod : (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₀) : ℝ≥0∞)⁻¹
          = ((Fintype.card A * Fintype.card (Preimage ψ a₀) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
          (Or.inr (Nat.cast_ne_zero.mpr (hfiber_pos _).ne'))]
      rw [hmass, hprod] at heq
      have hcard_eq : Fintype.card A * Fintype.card (Preimage ψ a₀)
          = Fintype.card B := by
        have h := congrArg Inv.inv heq
        simp only [inv_inv] at h
        exact_mod_cast h
      have hall : ∀ x : A, Fintype.card (Preimage ψ x)
          = Fintype.card (Preimage ψ a₀) := by
        intro x
        by_contra hne
        have hlt : Fintype.card (Preimage ψ a₀)
            < Fintype.card (Preimage ψ x) :=
          lt_of_le_of_ne (hmin x) (Ne.symm hne)
        have hsum_lt : (∑ _a : A, Fintype.card (Preimage ψ a₀))
            < ∑ a, Fintype.card (Preimage ψ a) :=
          Finset.sum_lt_sum (fun a _ => hmin a)
            ⟨x, Finset.mem_univ x, hlt⟩
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← hsum_fiber, ← hcard_eq] at hsum_lt
        exact lt_irrefl _ hsum_lt
      rw [hall a, hall a']
  · -- (3) Minimum mass attained at a largest fiber.
    obtain ⟨a₁, -, ha₁⟩ := Finset.exists_max_image Finset.univ
      (fun a => Fintype.card (Preimage ψ a))
      (Finset.univ_nonempty)
    obtain ⟨b₁, hb₁⟩ := hψ a₁
    have hmax : ∀ a, Fintype.card (Preimage ψ a)
        ≤ Fintype.card (Preimage ψ a₁) :=
      fun a => ha₁ a (Finset.mem_univ a)
    have hmass : Pr{let x ← ($ᵗ A >>= fun a =>
          sampleUniformPreimage ψ a (preimage_nonempty ψ hψ a))}[x = b₁]
        = (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₁) : ℝ≥0∞)⁻¹ := by
      rw [hpoint b₁, hb₁]
    refine ⟨a₁, b₁, hb₁, hmax, hmass, ?_, ?_⟩
    · intro b
      rw [hpoint b, hmass]
      exact mul_le_mul le_rfl (ENNReal.inv_le_inv.mpr
        (by exact_mod_cast hmax (ψ b) :
          (Fintype.card (Preimage ψ (ψ b)) : ℝ≥0∞)
            ≤ Fintype.card (Preimage ψ a₁))) (zero_le ((Fintype.card A : ℝ≥0∞)⁻¹))
    · have hle : Fintype.card B
          ≤ Fintype.card A * Fintype.card (Preimage ψ a₁) := by
        rw [hsum_fiber]
        calc (∑ a, Fintype.card (Preimage ψ a))
            ≤ ∑ _a : A, Fintype.card (Preimage ψ a₁) :=
              Finset.sum_le_sum fun a _ => hmax a
          _ = Fintype.card A * Fintype.card (Preimage ψ a₁) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hprod : (Fintype.card A : ℝ≥0∞)⁻¹ *
            (Fintype.card (Preimage ψ a₁) : ℝ≥0∞)⁻¹
          = ((Fintype.card A * Fintype.card (Preimage ψ a₁) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
          (Or.inr (Nat.cast_ne_zero.mpr (hfiber_pos _).ne'))]
      rw [hmass, hprod]
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hle)

#print axioms result
