/- Reading edition
P.M37201 · How do the five quantitative estimates assemble into local concentration?

This module proves EntropyToObstructionReduction (P.M64160, source line 61) in the sole public
theorem three_set_estimate_of_inputs (w294408 : w620573, source lines 47–158). It takes five
inputs — ExplicitCopyEntropyBound, HasBoundedFibers, QuotientEntropyGivenProductBound,
ValuationScaleOfCopySeparation, and ExplicitValuationClosenessBound — and deduces
ObstructionOfSmallSumProduct (P.M64160, source lines 54–59): for n, u, R₀ : ℕ with
expTower 3 (3 * 10⁸ * (n + 1)²) ≤ u and 1 ≤ R₀, a number field K with finrank ℚ K ≤ u, and
nonempty A, B, C : Finset K with 0 ∉ A, 0 ∉ C, #A, #B, #C ≤ N,
  2^((u + 2)³) * (10 * R₀)^(10 * (n + 1)) ≤ N,
#(A + B) ≤ #A * #B * N^(-1/(n+1)), and #(A * C) ≤ #A * #C * N^(-1/(n+1)), there holds
LocalConcentration K (1 / u) u R₀.

Supporting private theorems (lines 16–45):
- one_lt_of_log_pos (w404578, lines 16–21): 0 < WithZero.log y implies 1 < y.
- finite_valuation_order_support (w449123, lines 23–35): {q | valuationOrder2 q x ≠ 0} is finite,
  contained in the union of the supports of x and x⁻¹.
- valuation_condition_mono (w594957, lines 37–42): LocalConcentration K κ K₁ R₀ is downward
  monotone in κ and upward monotone in K₁.
- two_pow_mul_le_of_add_le (w257056, lines 44–45): a + b ≤ c implies 2^a * b ≤ 2^c.

Proof of three_set_estimate_of_inputs (lines 47–158):
1. Parameters and tower inequalities (lines 50–95). Set s = 70 * (n + 1), t = 2^(16000 * s²),
   m = (n + 1)², X = 3 * 10⁸ * (n + 1)², and η = 1 / (n + 1). From expTower 3 X = 2^(2^(2^X)) ≤ u,
   derive 2 * 10¹² * m ≤ u, 2^(50 * s) * (120 * (n + 1)) ≤ u, t ≤ u, 2^(2^(200 * t³)) ≤ u, s ≤ t,
   and 2^(50 * s) ≤ t, plus η / 70 * s = 1, 1 ≤ η / 70 * t, and 1 ≤ (1 / 2^(50 * s)) * t.
2. Instantiate entropy and fiber inputs (lines 96–141). Feed (s, η / 70) into
   ExplicitCopyEntropyBound and HasBoundedFibers to get CopyEntropyBound (η / 70) (1 / 2^(50 * s))
   and CopySeparationOrVanishing (η / 70) (1 / t) t. Use the lower bound on N (with log 2 ≥ 1/2
   and finrank ℚ K ≤ u) to check the threshold for QuotientEntropyGivenProductBound (line 134),
   together with log (10 * R₀) ≤ η * log N / 10 and 60 / ((1 / 2^(50 * s)) * η) ≤ log N.
3. Build P and find a stuck state (lines 142–151). Take the union of the finite valuation supports
   of A ∪ C (via w449123) and insert one prime of 𝓞 K from RingOfIntegers.not_isField K so P is
   nonempty. Apply exists_stable_state_of_small_growth (P.M26826) with archimedeanDyadicSetoid K
   to obtain σ with σ.mu ≤ archimedeanDyadicSetoid K and σ.IsStuck P A B C (η / 70) (1 / 2^(50 * s))
   R₀.
4. Extract local concentration and relax constants (lines 152–158). Apply
   local_concentration_of_stuck (P.M39317), supplying each bad prime q via
   ValuationScaleOfCopySeparation and ExplicitValuationClosenessBound (lines 154–156), to get
   LocalConcentration K (1 / 2^(2^(200 * t³))) t R₀; relax to (1 / u, u) via w594957.

Hypotheses and boundary cases: n = 0 is allowed. 1 ≤ R₀ ensures 0 < 10 * R₀ when taking logs. In
w449123, x = 0 has valuationOrder2 q 0 = 0 (since WithZero.log 0 = 0), so its support is empty.

Small-case check: at n = 0, m = 1, s = 70, s² = 4900, t = 2^78,400,000, and X = 3 * 10⁸. Then
8 + 3 * 16000 * 4900 = 235,200,008 ≤ 3 * 10⁸, 2^(50 * 70) = 2^3500 ≤ t, and
4 * (10⁸ * 4900) = 1.96 * 10¹² ≤ 2 * 10¹² ≤ 2⁴¹ = 2,199,023,255,552, with η = 1 and η / 70 = 1/70.

P.M05309 (ExplicitSumProductCorollaries) is the sole direct importer of this module and calls
three_set_estimate_of_inputs.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.F.FiniteConditionalEntropyLaws
public import P.Consequences.S.SumProductStateDecomposition
public import P.Consequences.U.UniformEntropyFiberCounting
public import P.Consequences.I.InitialStateAndStableRefinement
public import P.Consequences.S.StuckStateLocalConcentration

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField IsDedekindDomain Module StatementData
open scoped Pointwise Classical

private theorem one_lt_of_log_pos {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem finite_valuation_order_support {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | valuationOrder2 q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, valuationOrder2] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact one_lt_of_log_pos (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply one_lt_of_log_pos
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem valuation_condition_mono {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : LocalConcentration K κ K₁ R₀) : LocalConcentration K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, hClassesNonempty, hwt, hsum, hClassRatios, hLargeClassWeight, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, hClassesNonempty, hwt, hsum, hClassRatios, hLargeClassWeight, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem two_pow_mul_le_of_add_le {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem three_set_estimate_of_inputs : EntropyToObstructionReduction := by
  intro hCopyEntropyInput hSepInput hFiberInput hValScaleInput hClosenessInput n u R₀ hu hR₀ K _ _ hDegreeLeU A B C N hA hB hC hZeroNotMemA hZeroNotMemC hAN hBN hCN hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hXEq⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hXEq] at hu
  have hX : X = 300000000 * m := by rw [hXEq, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have hSSqEq : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have hDoublePowXLeU : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hDoublePowXLeU
  have hScaledMLeU : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((two_pow_mul_le_of_add_le (by omega)).trans hY)
  have hPowMulSuccLeU : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (two_pow_mul_le_of_add_le (by omega)).trans hY
  have hTLeU : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [hSSqEq]; omega)).trans hY
  have hDoublePowTCubeLeU : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [hSSqEq]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hSSqEq]; omega))
  have hTwoPowLeT : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [hSSqEq]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have hNCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hEtaPos : 0 < η := by positivity
  have hEtaLeOne : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hSCastEq : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [hSCastEq]; positivity
  have hTCastEq : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have hEtaDivSeventyLeOne : η / 70 ≤ 1 := by linarith
  have hOneLeEtaDivMulS : 1 ≤ η / 70 * s := le_of_eq (by rw [hSCastEq, hη]; field_simp)
  have hOneLeEtaMulS : 1 ≤ η * s := by
    have : η * s = 70 := by rw [hSCastEq, hη]; field_simp
    linarith
  have hInvPowPos : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have hInvPowLeHalf : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have hTCastPos : (0 : ℝ) < t := by rw [hTCastEq]; positivity
  have hOneLeEtaDivMulT : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [hSCastEq, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have hOneLeInvPowMulT : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hTwoPowLeT
  have hCopyBound : CopyEntropyBound (η / 70) (1 / 2 ^ (50 * s)) := hCopyEntropyInput s (η / 70) hEtaDivSeventyLeOne hOneLeEtaDivMulS
  have hCopySepBound : CopySeparationOrVanishing (η / 70) (1 / (t : ℝ)) t := by rw [hTCastEq]; exact hSepInput s (η / 70) hEtaDivSeventyLeOne hOneLeEtaDivMulS
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have hTwoPowCubeLeN : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have hScaledRPowLeN : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have hCubeMulLogTwoLeLogN : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast hTwoPowCubeLeN)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hScaledLogRLeLogN : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast hScaledRPowLeN)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hLogTwoLower := Real.log_two_gt_d9
  have huCubeNonneg : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have hHalfCubeLeLogN : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) huCubeNonneg
    linarith
  have hHalfULeLogN : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast hDegreeLeU
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hLogFinrankNonneg : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hLogFinrankLe : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have hScaledSuccSqLeU : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast hScaledMLeU
    rw [hm] at this; push_cast at this; exact this
  have hFinrankLogProductLeLogN : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLogFinrankLe hLogFinrankNonneg (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [hSCastEq]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := hHalfCubeLeLogN
  have hstart := hFiberInput s η hEtaLeOne hOneLeEtaMulS K A B C N hA hB hC hZeroNotMemA hZeroNotMemC hAN hBN hCN hFinrankLogProductLeLogN hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have hInvEtaScaleLeLogN : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have hScaledLeU : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast hPowMulSuccLeU
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (finite_valuation_order_support x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have hVanishOutsideP : ∀ q ∉ P, ∀ x ∈ A ∪ C, valuationOrder2 q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, hMuLeDyadic, hσ⟩ := exists_stable_state_of_small_growth finite_entropy_laws sum_product_state_decomposition count2 η (1 / 2 ^ (50 * s)) R₀ K P A B C N (archimedeanDyadicSetoid K)
    hEtaPos hEtaLeOne hInvPowPos hInvPowLeHalf hR₀ hA hB hC hZeroNotMemA hZeroNotMemC hAN hBN hCN hP hVanishOutsideP hR hInvEtaScaleLeLogN hstart hAB hAC
  have hLocalConc := local_concentration_of_stuck (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ hInvPowPos hInvPowLeHalf hR₀
    hB hC hZeroNotMemA hZeroNotMemC hVanishOutsideP hMuLeDyadic hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := hValScaleInput (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 hEtaDivSeventyLeOne (by positivity) hTCastPos hCopySepBound R₀ K P
        A B C σ hB hC hZeroNotMemA hZeroNotMemC hσ q hq
      exact ⟨Δ, m', hΔ, hClosenessInput t (η / 70) (1 / 2 ^ (50 * s)) hOneLeEtaDivMulT hOneLeInvPowMulT hCopyBound R₀ K P A B C σ hB hC hZeroNotMemC hσ q hq Δ m' hΔ⟩
  refine valuation_condition_mono ?_ (by exact_mod_cast hTLeU) hLocalConc
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hDoublePowTCubeLeU)

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
