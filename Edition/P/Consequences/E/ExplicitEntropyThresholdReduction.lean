/- Reading edition
P.M10633 · How is the explicit dyadic threshold 2⁻⁵⁰ˢ deduced for the copy-entropy bound?

For finite probability distributions μ₁, μ₂, maps x, y into an additive commutative group G,
and a random variable W that determines (al ω₁, be ω₂, x ω₁ + y ω₂) on supp(μ₁ × μ₂)
(IsDeterminedBy in P.M77800 puts the determining variable first; al, be, W take values in
arbitrary types), CopyEntropyBound ε κ (w652399, P.M46938) states that if the copy-disagreement
probability under (μ₁ × μ₂).copyFiltration W satisfies P(x₁ ≠ x₂) ≤ κ, then
  H(x₁ | W) ≤ ε * (H(x | al) + H(y | be)).
The main exported theorem entropy_estimate_dyadic_threshold (w388857, source lines 124–131)
proves ExplicitCopyEntropyBound (w761328, P.M64160): for all s : ℕ and ε : ℝ with ε ≤ 1 and
1 ≤ ε * s, CopyEntropyBound ε (1 / 2^(50 * s)) holds. Both 0 < ε and 1 ≤ s follow from ε ≤ 1,
1 ≤ ε * s, and 0 ≤ (s : ℝ).

1. Logarithmic error estimate (w261663, source lines 13–46). For 0 < ε ≤ 1 and
   κ = ε² * exp(-22 / ε) / 100 > 0, expanding log κ = 2 log ε - 22 / ε - log 100 and using
   1 - ε⁻¹ ≤ log ε (one_sub_inv_le_log_of_pos), log 100 ≤ 7 log 2 (since 100 ≤ 2⁷ = 128),
   Real.log_two_lt_d9, and 1 ≤ ε⁻¹ yields 1 - log κ + log 2 ≤ 31 ε⁻¹ (lines 33–37). Multiplying
   by κ gives (31/100) ε exp(-22 / ε) ≤ (ε/2) exp(-21 / ε) since 31/100 ≤ 1/2 and
   exp(-22 / ε) ≤ exp(-21 / ε).
2. Exponential threshold (w862531, source lines 48–79). Applies small_entropy_summand_recovery
   (P.M79585) and cond_entropy_bound_of_sq_sum (P.M58859) to finite_entropy_laws (P.M90936) to
   obtain SmallEntropyCopyBound and CopyCollisionBound (P.M46938). For
   0 < ε ≤ 1, exp(-22 / ε) ≤ 1 gives 0 < κ ≤ ε² / 100 ≤ 1/4 and √κ ≤ ε / 2. Set
   H₀ = H(x | al) + H(y | be):
   - If H₀ < exp(-21 / ε) (line 68), SmallEntropyCopyBound directly gives H(x₁ | W) ≤ ε H₀.
   - If exp(-21 / ε) ≤ H₀ (lines 69–79), CopyCollisionBound gives
     H(x₁ | W) ≤ κ (1 - log κ) + κ log 2 + √κ * H₀; step 1 bounds the first two terms by
     (ε/2) exp(-21 / ε) ≤ (ε/2) H₀, and √κ * H₀ ≤ (ε/2) H₀ (using H₀ ≥ 0) yields ε H₀.
3. Monotonicity in κ (w635014, source lines 82–84). CopyEntropyBound ε κ implies
   CopyEntropyBound ε κ' for any κ' ≤ κ by transitivity of P(x₁ ≠ x₂) ≤ κ' ≤ κ.
4. Dyadic weakening (w333274, source lines 86–122; assembled in w388857, lines 124–131). From
   ε ≤ 1 and 1 ≤ ε * s (so 0 < ε, 1 ≤ s, and 1/s ≤ ε):
   - 2^(-(32 s)) = exp(-32 s log 2) ≤ exp(-22 / ε) by Real.log_two_gt_d9 and 1/ε ≤ s.
   - 100 s² ≤ 2⁷ * 2^(2 s) = 2^(7 + 2 s) ≤ 2^(18 s) (since s ≤ 2^s and 1 ≤ s).
   - 1 / s² ≤ ε².
   Splitting 2^(50 s) = 2^(18 s) * 2^(32 s) gives 1 / 2^(50 s) ≤ ε² exp(-22 / ε) / 100, and
   step 3 transfers step 2 to the dyadic threshold.

Sanity check: at s = 1, ε = 1, 100 * 1² = 100 ≤ 2¹⁸ = 262144, 32 log 2 ≈ 22.18 > 22, so
2⁻⁵⁰ ≈ 8.88e-16 ≤ exp(-22)/100 ≈ 2.79e-12; in step 1, 1 - log κ + log 2 ≈ 28.30 ≤ 31.
Note s = 0 is vacuously excluded by 1 ≤ ε * 0.

Called by P.M05309 (effective_height_results) as the first argument to
three_set_estimate_of_inputs.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.F.FiniteConditionalEntropyLaws
public import P.Consequences.S.SmallEntropySummandRecovery
public import P.Consequences.C.ConditionalEntropySquareSumEstimate

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real

private lemma entropy_error_le_exp_bound (ε : ℝ) (hε : 0 < ε) (hEpsLe14 : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hExpNegPos : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hKappaPos2 : 0 < κ := by positivity
  have hLogKappa : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hExpNegPos.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hLogLower : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have hLog100 : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hEpsLe14
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [hLogKappa]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound hKappaPos2.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]

theorem entropy_estimate_exp_threshold (ε : ℝ) (hε : 0 < ε) (hEpsLe14 : ε ≤ 1) :
    CopyEntropyBound ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have hSmallEntropy : SmallEntropyCopyBound := small_entropy_summand_recovery finite_entropy_laws
  have hCollision : CopyCollisionBound := cond_entropy_bound_of_sq_sum finite_entropy_laws
  unfold CopyEntropyBound
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have hExpNegPos : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have hExpLeOne : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have hKappaPos2 : 0 < κ := by positivity
  have hKappaLeSqDivHundred : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have hKappaLe : κ ≤ 1 / 4 := by nlinarith
  have hSqrtLe : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hCopyDiffLe
  by_cases hH : μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε)
  · exact hSmallEntropy ε hε hEpsLe14 μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := hCollision κ hKappaPos2 hKappaLe μ₁ μ₂ x al y be W h₁ h₂ hW hCopyDiffLe
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      entropy_error_le_exp_bound ε hε hEpsLe14
    have hEntropyNonneg : 0 ≤ μ₁.condEntropy x al + μ₂.condEntropy y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.condEntropy x al + μ₂.condEntropy y be) ≤
        ε / 2 * (μ₁.condEntropy x al + μ₂.condEntropy y be) :=
      mul_le_mul_of_nonneg_right hSqrtLe hEntropyNonneg
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.condEntropy x al + μ₂.condEntropy y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith


theorem entropy_estimate_threshold_mono {ε κ κ' : ℝ} (h : CopyEntropyBound ε κ) (hκ : κ' ≤ κ) : CopyEntropyBound ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hCopyDiffLe
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (hCopyDiffLe.trans hκ)

theorem dyadic_le_exp_threshold (s : ℕ) (ε : ℝ) (hEpsLe14 : ε ≤ 1) (hEpsS : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have hLog2 := Real.log_two_gt_d9
  have hDyadicLeExp : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have hPolyLeDyadic : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have hsOne : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPolyLeDyadicReal : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast hPolyLeDyadic
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hPolyLeDyadicReal (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr

theorem entropy_estimate_dyadic_threshold : ExplicitCopyEntropyBound := by
  intro s ε hEpsLe14 hEpsS
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @entropy_estimate_threshold_mono ε _ _ (entropy_estimate_exp_threshold ε hε0 hEpsLe14) (dyadic_le_exp_threshold s ε hEpsLe14 hEpsS)

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
