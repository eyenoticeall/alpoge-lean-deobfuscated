/- Reading edition
P.M64804 · How do prime-power grouping and prime selection yield a truncated count lower bound?

In project-03 (namespace ArithmeticCore.Roth2), truncated_count_assembly (w803237, source lines
67–426) proves truncatedCountAssembly (P.M04309, line 127), turning the six factor-system inputs
(commonPrimePowerDividesLeading, factorSplittingProperties, groupedExponentBounds,
primePowerGroupProperties, primePowerGroupLogBound, factorThresholdInequality) into
primeSelectionToTruncatedCount (P.M77217, line 105). Given 3 ≤ d, factorParameterConditions n d k
r K h e t₀ (κ + β) β (P.M77217, line 88), uniformFactorAuxBound, PrimeSelectionBound, a squarefree
homogeneous degree-d form F ∈ ℤ[X₀, X₁] with a₀ := F(1, 0) ≠ 0, and balanced coprime x, y > 0
(x ≤ (d + 2) y, y ≤ (d + 2) x) with m := F(x, y) ≠ 0 and logHeightThresholdConstant J₀ Q k ·
(1 + log ‖F‖) ≤ log H (H := min x y, threshold (J₀ + Q + 1)(k + 1)² in P.M10391, line 19), it
proves (d − κ − 2 β) · log H < truncatedLogCounting (n − 1) m (P.M77217, line 100).

1. Logarithmic splitting helpers (source lines 12–64). Writing u := leadingCofactorOfY a₀ y m,
   c := leadingDivisorOfY a₀ y m, and s := coprimePartOfValue a₀ y m,
   log_y_sub_log_leading_le_height (w823559, lines 12–43) shows that for a₀ ≠ 0, 0 < y,
   u · c = |y|, and c ∣ |a₀|, one has log y − log |a₀| ≤ integerLogHeight u (deducing u, c > 0).
   log_val_sub_log_leading_le_coprime (w853024, lines 45–64) shows that for a₀ ≠ 0, m ≠ 0,
   s ∣ |m|, and (|m| / s) ∣ |a₀|, one has log |m| − log |a₀| ≤ log s. Both helpers are public.
2. Height normalizations and thresholds (source lines 67–287). Assume for contradiction that
   truncatedLogCounting (n − 1) m ≤ (d − κ − 2 β) · log H (lines 73–75). Unpack the parameter
   bounds (lines 76–86) and set logPad := log (binaryCoeffNorm F) ≥ 0, H := min x y ≥ 1,
   logH := log H ≥ (k + 1)² (1 + logPad) ≥ 1, J := 4 (d + 2) logH, lam := logH / J,
   s := 1 / (K + e), and w := s · logH (lines 87–188). Bound the log heights of x, y in
   [logH, log(d + 2) + logH] and lm := log |m| ≤ min(J / 4, d (1 + s) logH) (lines 147–225).
   Nonnegativity of truncatedLogCounting gives 0 ≤ d − κ − 2 β, β ≤ d, n ≤ r, and
   (n / r) · lm ≤ (β / 2) · logH (lines 226–252). With la := log |a₀| ≤ logPad (2 k · la ≤ logH),
   split y and m via hS and step 1 to obtain logH − la ≤ logCofactor and, via hFG,
   lm − la − (d − κ) logH + (3/2) β logH ≤ G := ∑_{i ≤ r²} max(i − (n − 1), 0) log
   (primePowerGroup r i a₀ y m) (truncated ℕ subtraction, lines 253–285). Apply P.M03987's
   factor_threshold_energy_bound (w855726, line 10) and factor_height_term_bound (w310246, line
   94) for both vanishing thresholds (lines 286–287).
3. Prime selection (source lines 288–397). Check every coordinate of z := factorSystemPoint r F x
   y and every constraint value has height ≤ J / 4 (lines 288–306). Extract D ≠ 0 from hN with
   integerLogHeight D ≤ k (1 + logPad) ≤ logH, giving x y m D ≠ 0 and integerLogHeight (x y m D)
   ≤ k · J (lines 307–320). Evaluate the two weighted constraint sums (lines 321–352), set
   τ l := integerLogHeight (z l) / J, and apply hC to get a prime p > k with ¬ p ∣ x y m D such
   that every polynomial in the null space vanishes at z (lines 353–397).
4. Contradiction (source lines 398–426). Verify τ (inl 0), τ (inl 1) ≤ (1 + s) lam (via
   log(d + 2) ≤ s · logH), τ (inl 2) ≤ (lm / logH) lam, and 0 ≤ lm / logH ≤ d (1 + s), then call
   hAuxNonvanish to produce a polynomial in the same null space not vanishing at z.

Sanity check: for a₀ = 6, y = 12, and m = 18 (every common prime power of 12 and 18 divides 6),
leadingDivisorOfY = 3, leadingCofactorOfY = 4, and coprimePartOfValue = 9 (18 / 9 = 2 ∣ 6); step 1
gives log 12 − log 6 = log 2 ≤ log 4 and log 18 − log 6 = log 3 ≤ log 9.

truncated_count_assembly is used directly only by P.M24323 (MainBoundsAssembly, line 58,
prime_selection_to_truncated_count); the two public helper theorems have 0 external callers.
-/

module
public import P.Roth.F.FactorSystemPolynomialBounds
public import P.Roth.F.FactorSystemPointProperties
public import P.Roth.F.FactorThresholdInequalityCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_y_sub_log_leading_le_height {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : leadingCofactorOfY a₀ y m * leadingDivisorOfY a₀ y m = y.natAbs) (hc : leadingDivisorOfY a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ integerLogHeight (leadingCofactorOfY a₀ y m : ℤ) := by
  have hyPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hNatAbsCast : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) * (leadingDivisorOfY a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, hNatAbsCast, abs_of_pos hyPos]
  have hc1 : leadingDivisorOfY a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have hCastLeA : ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hNatAbsCast]
    exact_mod_cast hc1
  have hcpos : 0 < ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (leadingDivisorOfY a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR hyPos.ne
    · exact_mod_cast h0
  have hCofactorPos : 0 < ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (leadingCofactorOfY a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR hyPos.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    have : 0 < leadingCofactorOfY a₀ y m := by exact_mod_cast hCofactorPos
    exact_mod_cast this
  have hlu : integerLogHeight (leadingCofactorOfY a₀ y m : ℤ) = Real.log ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    rw [integerLogHeight, Int.cast_natCast, abs_of_pos hCofactorPos, max_eq_right hu1]
  have hLogYSplit : Real.log y = Real.log ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) + Real.log ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul hCofactorPos.ne' hcpos.ne', hyR]
  have hlc : Real.log ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos hCastLeA
  rw [hlu]
  linarith

theorem log_val_sub_log_leading_le_coprime {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : coprimePartOfValue a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / coprimePartOfValue a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (coprimePartOfValue a₀ y m) := by
  have hNatAbsCast : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have hCoprimePos : 0 < coprimePartOfValue a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have hQuotPos : 0 < m.natAbs / coprimePartOfValue a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have hMulAbs : ((coprimePartOfValue a₀ y m : ℕ) : ℝ) * ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, hNatAbsCast]
  have hQuotLeAbs : ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hNatAbsCast]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have hCoprimeCast : (0 : ℝ) < (coprimePartOfValue a₀ y m : ℕ) := by exact_mod_cast hCoprimePos
  have hQuotCastPos : (0 : ℝ) < ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) := by exact_mod_cast hQuotPos
  have h1 : Real.log |(m : ℝ)| = Real.log ((coprimePartOfValue a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) := by
    rw [← hMulAbs, Real.log_mul hCoprimeCast.ne' hQuotCastPos.ne']
  have h2 : Real.log ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hQuotCastPos hQuotLeAbs
  linarith

set_option maxHeartbeats 400000 in
theorem truncated_count_assembly : truncatedCountAssembly := by
  intro hM hS hT hE hFG hThreshIneq n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF hLeadingNe x y hx hy hxy hxH hyLeScaledX hm hThreshLeLogH
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, evalBinary F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, hmDef⟩ : ∃ m : ℤ, evalBinary F x y = m := ⟨_, rfl⟩
  have haZeroNe : a₀ ≠ 0 := ha₀ ▸ hLeadingNe
  have hm' : m ≠ 0 := hmDef ▸ hm
  by_contra hcon
  push Not at hcon
  rw [hmDef] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, hFourLeKE, hZeroLtN, _, hhk, hKELeK, hdk, hrk, hRSqKELeK, hdt, hTwoLeR, _, hBetaRLower, hKappaBetaNonneg, _⟩ := hG'
  have hOneLeK : 1 ≤ k := by omega
  have hTwoLeK : 2 ≤ k := by omega
  have hdLeK : d ≤ k := by omega
  have hrSqLeK : r ^ 2 + 1 ≤ k := by linarith
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hFourMulDAddTwoLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hkPos : (0 : ℝ) < k := by linarith
  have hKAddELeSmallK : ((K : ℝ) + e) ≤ k := by exact_mod_cast hKELeK
  have hFourLeKAddE : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hFourLeKE
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hLeadingNe (by simp [evalBinary])
  have hPadGeOne : 1 ≤ binaryCoeffNorm F := one_le_padded_tensor_of_ne_zero2 hF0
  obtain ⟨logPad, hLogPadDef⟩ : ∃ logPad : ℝ, logPad = Real.log (binaryCoeffNorm F) := ⟨_, rfl⟩
  have hLogPadNonneg : 0 ≤ logPad := hLogPadDef ▸ Real.log_nonneg hPadGeOne
  obtain ⟨H, hHEqMin⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← hHEqMin] at hThreshLeLogH hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hHLeX : H ≤ x := hHEqMin ▸ min_le_left _ _
  have hHLeY : H ≤ y := hHEqMin ▸ min_le_right _ _
  have hOneLeH : 1 ≤ H := hHEqMin ▸ le_min hx1 hy1
  have hHPos : 0 < H := by linarith
  have hxUpper : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHEqMin, h2]
      nlinarith
    · rw [hHEqMin, h2]
      exact h1
  have hyUpper : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast hyLeScaledX
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHEqMin, h2]
      exact h1
    · rw [hHEqMin, h2]
      nlinarith
  obtain ⟨logH, hLogHDef⟩ : ∃ logH : ℝ, logH = Real.log H := ⟨_, rfl⟩
  rw [← hLogHDef] at hThreshLeLogH hcon
  unfold logHeightThresholdConstant at hThreshLeLogH
  push_cast at hThreshLeLogH
  rw [← hLogPadDef] at hThreshLeLogH
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at hThreshLeLogH
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * logPad = (k : ℝ) * k * logPad + 2 * k * logPad + logPad := by rw [hcd]; ring
  have hcEq : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have hJ0CastNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hJLe : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 hJ0CastNonneg
  have hQLogLe : (Q : ℝ) * logPad * 1 ≤ Q * logPad * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hQNonneg hLogPadNonneg)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg hQNonneg hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * logPad := mul_nonneg (mul_nonneg hJ0CastNonneg hc0) hLogPadNonneg
  have hn3 : (0 : ℝ) ≤ Q * c * logPad := mul_nonneg (mul_nonneg hQNonneg hc0) hLogPadNonneg
  have hcLogNonneg : (0 : ℝ) ≤ c * logPad := mul_nonneg hc0 hLogPadNonneg
  have hJcNonneg : (0 : ℝ) ≤ J₀ * c := mul_nonneg hJ0CastNonneg hc0
  have hcScaleLe : c * (1 + logPad) ≤ logH := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ logH := by linarith
  have hQl : (Q : ℝ) * logPad ≤ logH := by linarith
  have hScaleGeOne : 1 ≤ logH := by linarith
  have hScalePos : 0 < logH := by linarith
  have hkkLog : (0 : ℝ) ≤ (k : ℝ) * k * logPad := by positivity
  have hkQuadraticLe : (k : ℝ) * k + 2 * k * logPad ≤ logH := by linarith
  have hLogLeMul : logPad ≤ (k : ℝ) * logPad := le_mul_of_one_le_left hLogPadNonneg (by exact_mod_cast hOneLeK)
  have hLogDAddTwoUpper : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogDNonneg : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogHeightUpper : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → integerLogHeight v ≤ Real.log ((d : ℝ) + 2) + logH := by
    intro v hv1 hvUpper
    have hvCastPos : (0 : ℝ) < v := by linarith
    have hvNeZero : v ≠ 0 := by exact_mod_cast hvCastPos.ne'
    have hDTwoNe : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hvNeZero, abs_of_pos hvCastPos, hLogHDef, ← Real.log_mul hDTwoNe hHPos.ne']
    exact Real.log_le_log hvCastPos hvUpper
  have hLogHLeHeight : ∀ v : ℤ, H ≤ (v : ℝ) → logH ≤ integerLogHeight v := by
    intro v hHLeV
    have hvCastPos : (0 : ℝ) < v := by linarith
    have hvNeZero : v ≠ 0 := by exact_mod_cast hvCastPos.ne'
    rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hvNeZero, abs_of_pos hvCastPos, hLogHDef]
    exact Real.log_le_log hHPos hHLeV
  have hxLogHeightUpper := hLogHeightUpper x hx1 hxUpper
  have hyLogHeightUpper := hLogHeightUpper y hy1 hyUpper
  have hLogHLeXHeight := hLogHLeHeight x hHLeX
  have hLogHLeYHeight := hLogHLeHeight y hHLeY
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logH := ⟨_, rfl⟩
  have hJPos : 0 < J := by
    rw [hJEq]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hScalePos
  have hJDivFour : J / 4 = ((d : ℝ) + 2) * logH := by rw [hJEq]; ring
  have hScaleLeJ : logH ≤ J := by
    have := mul_nonneg hdNonneg hScalePos.le
    rw [hJEq]; linarith
  obtain ⟨lam, hLamEq⟩ : ∃ lam : ℝ, lam = logH / J := ⟨_, rfl⟩
  obtain ⟨s, hSEq⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hSEq]; positivity
  have hLamNonneg : 0 ≤ lam := by
    rw [hLamEq]
    exact div_nonneg hScalePos.le hJPos.le
  obtain ⟨w, hwDef⟩ : ∃ w : ℝ, w = s * logH := ⟨_, rfl⟩
  have hWeightEqBound : ((K : ℝ) + e) * w = logH := by
    rw [hwDef, hSEq]
    field_simp
  have hw0 : 0 ≤ w := by rw [hwDef]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + logPad) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + logPad)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right hKAddELeSmallK hw0
      linarith
    exact le_of_mul_le_mul_left h1 hkPos
  have hdGeOne : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, hlmDef⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have hHeightM : integerLogHeight m = lm := by rw [hlmDef]; exact Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have hlmNonneg : 0 ≤ lm := hlmDef ▸ Real.log_nonneg hm1
  have hlmLogBound : lm ≤ logPad + d * Real.log ((d : ℝ) + 2) + d * logH := by
    have hDHPos : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hxUpper
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hyUpper
    have h1 := abs_eval_homogeneous_le_norm_mul_pow hF.1 hxa hya
    rw [hmDef] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos hPadGeOne).ne' (pow_pos hDHPos _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' hHPos.ne'] at h2
    rw [hlmDef, hLogPadDef, hLogHDef]
    linarith
  have hdSuccLeKSq : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) hkPos.le
  have hdLogLe : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hLogDAddTwoUpper hdNonneg
  have hlmSuccBound : lm ≤ ((d : ℝ) + 1) * logH := by linarith
  have hlmQuarter : lm ≤ J / 4 := by rw [hJDivFour]; linarith
  have hlmScaledBound : lm ≤ d * (1 + s) * logH := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + logPad)) ≤ d * w := mul_le_mul_of_nonneg_left hwk hdNonneg
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hdNonneg
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * logPad := by positivity
    have h4 : logPad ≤ d * logPad := le_mul_of_one_le_left hLogPadNonneg hdGeOne
    have h5 : d * (1 + s) * logH = d * logH + d * w := by rw [hwDef]; ring
    rw [h5]
    linarith
  have hTruncNonneg : 0 ≤ truncatedLogCounting (n - 1) m := by
    unfold truncatedLogCounting
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hGapNonneg : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hScalePos
    linarith
  have hBetaLeD : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hBetaMulR : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast hBetaRLower
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hBetaLeD hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have hRatioBound : (n : ℝ) / r * lm ≤ β / 2 * logH := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * logH) :=
      mul_le_mul_of_nonneg_left hlmSuccBound (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * logH) = (n : ℝ) / r * ((d : ℝ) + 1) * logH := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 hScalePos.le
    linarith
  obtain ⟨la, hLaDef⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have hAbsGeOne : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs haZeroNe
    exact_mod_cast this
  have hAbsLePad : |(a₀ : ℝ)| ≤ binaryCoeffNorm F := by
    have h1 := abs_eval_homogeneous_le_norm_mul_pow (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have hLaNonneg : 0 ≤ la := hLaDef ▸ Real.log_nonneg hAbsGeOne
  have hLaLe : la ≤ logPad := by rw [hLaDef, hLogPadDef]; exact Real.log_le_log (lt_of_lt_of_le one_pos hAbsGeOne) hAbsLePad
  have hla : 2 * (k : ℝ) * la ≤ logH := by
    have h1 : (k : ℝ) * la ≤ k * logPad := mul_le_mul_of_nonneg_left hLaLe hkPos.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, hCoprimeDvd, hQuotDvd, _⟩ := hS a₀ y m haZeroNe hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [hmDef]; exact h2))
  obtain ⟨logCofactor, hLogCofactorDef⟩ : ∃ logCofactor : ℝ, logCofactor = integerLogHeight ((leadingCofactorOfY a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : logH - la ≤ logCofactor := by
    have h1 := log_y_sub_log_leading_le_height haZeroNe hy hu hcd
    have hLogHLeLogY : logH ≤ Real.log y := by rw [hLogHDef]; exact Real.log_le_log hHPos hHLeY
    rw [hLogCofactorDef]
    rw [← hLaDef] at h1
    linarith
  clear hu
  obtain ⟨G, hGDef⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m) := ⟨_, rfl⟩
  have hLmSubLaLe : lm - la ≤ Real.log (coprimePartOfValue a₀ y m) := by
    rw [hlmDef, hLaDef]
    exact log_val_sub_log_leading_le_coprime haZeroNe hm' hCoprimeDvd hQuotDvd
  have hGLower : lm - la - (d - κ) * logH + 3 / 2 * β * logH ≤ G := by
    have h1 := hFG hT n r a₀ y m hTwoLeR hnr (by omega) hm'
    rw [← hlmDef, ← hGDef] at h1
    linarith
  obtain ⟨hEnergyThreshNonneg, hEnergyThreshLe⟩ := factor_threshold_energy_bound hThreshIneq hG hScalePos hJEq hLamEq hSEq hLaNonneg hla hlmNonneg hlmScaledBound hlu hGLower
  obtain ⟨hHeightThreshNonneg, hHeightThreshLe⟩ := factor_height_term_bound hG hScalePos hLogHLeXHeight hLogHLeYHeight hJEq hLamEq hSEq
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logH := le_mul_of_one_le_right (by linarith) hScaleGeOne
  have hxJ : integerLogHeight x ≤ J / 4 := by rw [hJDivFour]; linarith
  have hyHeightLe : integerLogHeight y ≤ J / 4 := by rw [hJDivFour]; linarith
  have hFormHeight : integerLogHeight (evalBinary F x y) ≤ J / 4 := by rw [hmDef, hHeightM]; exact hlmQuarter
  have hzJ : ∀ l, integerLogHeight (factorSystemPoint r F x y l) ≤ J / 4 := factorSystemPoint_height_le hM hS hT hE hF.1 hLeadingNe hy hxy hm hTwoLeR hxJ hyHeightLe hFormHeight
  have hOneHeight : integerLogHeight (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.integer_log_height_eq_zero_of_abs_le_one3 (by norm_num)]
    linarith
  have hEvalHeightQuarter : ∀ j f, integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 3)
      · simpa [factorConstraintPolynomials] using hOneHeight
    · simpa [factorConstraintPolynomials] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 0)
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 1)
    · simpa [factorConstraintPolynomials] using hOneHeight
  obtain ⟨D, hD0, hDLogHeight, hAuxNonvanish⟩ := hN F hF hLeadingNe
  have hProdNe : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have hmHeightQuarter : integerLogHeight m ≤ J / 4 := by rw [hHeightM]; exact hlmQuarter
  have hProdHeight : integerLogHeight (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.integer_log_height_mul_le4 (x * y * m) D
    have h2 := Liouville.integer_log_height_mul_le4 (x * y) m
    have h3 := Liouville.integer_log_height_mul_le4 x y
    have hkGeOne : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK
    have hkSqGe : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left hkGeOne hkPos.le
    have hDHeightLe : integerLogHeight D ≤ logH := by
      rw [← hLogPadDef] at hDLogHeight
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hTwoLeK) hJPos.le
    linarith
  have hSumZero : ∑ f : FactorConstraintIdx (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 f)) / J) = (K * logCofactor + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m)) := by
      intro i
      have hpos := factor_constraint_eval_pos hM hS hF.1 hLeadingNe hx hy hxy hm 0 (Sum.inr i)
      have hEvalEq : eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inr i)) =
          (primePowerGroup r i a₀ y m : ℤ) := by
        simp [factorConstraintPolynomials, factorSystemPoint, ha₀, hmDef]
      rw [hEvalEq] at hpos ⊢
      have hCastPos : (0 : ℝ) < ((primePowerGroup r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hpos.ne', Int.cast_natCast, abs_of_pos hCastPos]
      simp only [factorConstraintExponents, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m)),
      ← hGDef]
    have h0 : eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (leadingCofactorOfY a₀ y m : ℤ) := by
      simp [factorConstraintPolynomials, factorSystemPoint, ha₀, hmDef]
    rw [h0, ← hLogCofactorDef]
    simp only [factorConstraintExponents, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have hSumOne : ∑ f : FactorConstraintIdx (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (integerLogHeight x / J) + ((3 * h : ℕ) : ℝ) * (integerLogHeight y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [factorConstraintExponents, factorConstraintPolynomials, factorSystemPoint]
  obtain ⟨τ, hTauDef⟩ : ∃ τ : FactorSystemVar (r ^ 2 + 1) → ℝ, τ = fun l => integerLogHeight (factorSystemPoint r F x y l) / J := ⟨_, rfl⟩
  have hTauMul : ∀ l, τ l * J = integerLogHeight (factorSystemPoint r F x y l) := fun l => by rw [hTauDef, div_mul_cancel₀ _ hJPos.ne']
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    rw [hTauDef]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := hRSqKELeK
  obtain ⟨p, hp, hpNotDvdXYMD, hkp, hNullVanishes⟩ := hC J (factorSystemPoint r F x y) (factorRelations F (r ^ 2 + 1)) (factorConstraintPolynomials (r ^ 2 + 1))
    (factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (rothVanishingThresholds (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logH))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(hTauMul l).ge, le_of_mul_le_mul_right (by rw [hTauMul l]; linarith [hzJ l]) hJPos⟩)
    (fun i => ⟨polynomial_bound_factor_relations hF.1 hdLeK hrSqLeK hTwoLeK hPadGeOne (by rw [← hLogPadDef]; linarith) i,
      eval_factor_relation_eq_zero hM hS hT hE hF.1 hLeadingNe hy hxy hm hTwoLeR i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨polynomial_bound_factor_constraints hOneLeK hJPos.le 0 f, ?_, factor_constraint_eval_pos hM hS hF.1 hLeadingNe hx hy hxy hm 0 f,
          hEvalHeightQuarter 0 f⟩, factor_constraint_evals_coprime hS hT hE hxy hm hTwoLeR 0, hEnergyThreshNonneg, le_of_le_of_eq hEnergyThreshLe hSumZero.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨polynomial_bound_factor_constraints hOneLeK hJPos.le _ f, ?_, factor_constraint_eval_pos hM hS hF.1 hLeadingNe hx hy hxy hm _ f,
          hEvalHeightQuarter _ f⟩, factor_constraint_evals_coprime hS hT hE hxy hm hTwoLeR _, hHeightThreshNonneg, le_of_le_of_eq hHeightThreshLe hSumOne.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    hProdNe hProdHeight
  have hTauEq : ∀ l, τ l = integerLogHeight (factorSystemPoint r F x y l) / J := fun l => by rw [hTauDef]
  have hDivJLeMulLam : ∀ a c : ℝ, a ≤ c * logH → a / J ≤ c * lam := fun a c h => by
    rw [hLamEq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJPos.le
  have hLogDLe : Real.log ((d : ℝ) + 2) ≤ s * logH := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * logPad := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← hwDef]
    linarith
  have hzZero : factorSystemPoint r F x y (Sum.inl 0) = x := rfl
  have hzOne : factorSystemPoint r F x y (Sum.inl 1) = y := rfl
  have hz2 : factorSystemPoint r F x y (Sum.inl 2) = m := hmDef
  have hTauX : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [hTauEq, hzZero]
    exact hDivJLeMulLam _ _ (by linarith)
  have hTauY : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [hTauEq, hzOne]
    exact hDivJLeMulLam _ _ (by linarith)
  have hTauM : τ (Sum.inl 2) ≤ lm / logH * lam := by
    have h1 : lm / logH * lam = lm / J := by
      rw [hLamEq]
      field_simp
    rw [hTauEq, hz2, hHeightM, h1]
  have hlmRatio : lm / logH ≤ d * (1 + s) := by
    rw [div_le_iff₀ hScalePos]
    linarith
  obtain ⟨P, hP, hEvalPNeZero⟩ := hAuxNonvanish x y hx hy hxy hm p hp hkp (by rw [hmDef]; exact hpNotDvdXYMD) lam s (lm / logH) τ hLamNonneg hs0 (div_nonneg hlmNonneg hScalePos.le)
    hlmRatio hTauNonneg hTauX hTauY hTauM
  exact hEvalPNeZero (hNullVanishes P hP)

end ArithmeticCore.Roth2
