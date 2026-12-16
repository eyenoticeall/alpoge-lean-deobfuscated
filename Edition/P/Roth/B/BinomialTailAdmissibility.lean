/- Reading edition
P.M24449 (project-03) · Why does Chernoff admissibility imply binomial-tail admissibility?

This module proves the elementary upper bound binomialUpperTail n s ≤ (4 * s * (1 - s)) ^ n on
[0, 1 / 2] (w027890, P.M21204) and uses it to deduce ThueSiegelAdmissible (w449064, P.M21204) from
ThueSiegelAdmissibleChernoff (w433496, P.M21204).

1. Private binomial_upper_tail_le_pow (w214969, source lines 8–62): given 1 ≤ n and 0 ≤ s ≤ 1 / 2,
   write n = m + 1 (line 10). Since 0 ≤ s ≤ 1 - s, each summand's monomial satisfies
   s ^ (m + 1 + i) * (1 - s) ^ (m - i) ≤ s ^ (m + 1) * (1 - s) ^ m (lines 13–32). Splitting
   Nat.sum_range_choose (2 * m + 1) via Finset.sum_range_add bounds the sum of the upper half of
   binomial coefficients by 2 ^ (2 * m + 1) (lines 33–42; keeping the full power rather than
   2 ^ (2 * m)). Multiplying by 2 * (1 - s) ≥ 1 gives
   2 ^ (2 * m + 1) * s ^ (m + 1) * (1 - s) ^ m * (2 * (1 - s)) = (4 * s * (1 - s)) ^ (m + 1)
   (lines 44–62).
2. admissible_kappa_of_simple (w296109, lines 64–83): given 2 ≤ κ and
   (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n), handle n = 0 directly since binomialUpperTail 0 _ = 0
   (lines 67–68). For 0 < n, apply step 1 at s = 1 / κ ∈ [0, 1 / 2] and rewrite
   (4 * (1 / κ) * (1 - 1 / κ)) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) to obtain
   (d : ℝ) * binomialUpperTail n (1 / κ) ≤ 1 (lines 69–83).
3. admissibility_implies_binomial (w349279, lines 85–89): proves admissibilityImpliesBinomial
   (w780902, P.M77217), mapping SimpleOrSqrtKappa n d κ to ExtendedAdmissibleKappa n d κ by
   applying admissible_kappa_of_simple to the left disjunct and keeping the right disjunct
   n = 2 ∧ Real.sqrt (2 * d) ≤ κ unchanged.

Boundary cases: d = 0 works (0 ≤ 1). n = 0 is handled explicitly in admissible_kappa_of_simple
(binomial_upper_tail_le_pow assumes 1 ≤ n, though 0 ≤ 1 also holds at n = 0). For n ≥ 1 at s = 1 / 2
(κ = 2), binomialUpperTail n (1 / 2) = 1 / 2 while (4 * (1 / 2) * (1 / 2)) ^ n = 1, so κ = 2 is
Chernoff-admissible only for d ≤ 1 (whereas ThueSiegelAdmissible allows d ≤ 2).

Small-case check: for n = 1, s = 1 / 4, tail = 1 / 4 ≤ 3 / 4 = 4 * (1 / 4) * (3 / 4). For n = 2,
s = 1 / 4, tail = 3 * (1 / 4) ^ 2 * (3 / 4) + (1 / 4) ^ 3 = 5 / 32 ≤ 9 / 16 = (3 / 4) ^ 2. For
n = 2, d = 1, κ = 2, 1 * (4 * 1) ^ 2 = 16 ≤ 2 ^ 4 and 1 * binomialUpperTail 2 (1 / 2) = 1 / 2 ≤ 1.

Direct callers: admissibility_implies_binomial is called directly only by P.M86714
(DiophantineConstantChainAssembly, source lines 20, 26, and 30). admissible_kappa_of_simple has no
external callers (used only at line 88 of this file).
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

private theorem binomial_upper_tail_le_pow {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    binomialUpperTail n s ≤ (4 * s * (1 - s)) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1s : 0 ≤ 1 - s := by linarith
  have hss : s ≤ 1 - s := by linarith
  have hTermLe : ∀ i ∈ Finset.range (m + 1),
      (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤
        (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hPowLe : s ^ (m + 1 + i) * (1 - s) ^ (m + 1 - 1 - i) ≤ s ^ (m + 1) * (1 - s) ^ m := by
      have hsplit : (1 - s) ^ m = (1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [pow_add, hsplit]
      have hsi : s ^ i ≤ (1 - s) ^ i := pow_le_pow_left₀ hs0 hss i
      have hA : 0 ≤ s ^ (m + 1) := pow_nonneg hs0 _
      have hB : 0 ≤ (1 - s) ^ (m + 1 - 1 - i) := pow_nonneg h1s _
      calc s ^ (m + 1) * s ^ i * (1 - s) ^ (m + 1 - 1 - i)
          = s ^ (m + 1) * (s ^ i * (1 - s) ^ (m + 1 - 1 - i)) := by ring
        _ ≤ s ^ (m + 1) * ((1 - s) ^ i * (1 - s) ^ (m + 1 - 1 - i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsi hB) hA
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)
  have hChooseSumLe : (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) ≤
      2 ^ (2 * m + 1) := by
    have hChooseNatLe : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1) - 1).choose (m + 1 + i) ≤ 2 ^ (2 * m + 1) := by
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2]
      have hChooseSum := Nat.sum_range_choose (2 * m + 1)
      have hr : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by ring
      rw [hr, Finset.sum_range_add] at hChooseSum
      omega
    exact_mod_cast hChooseNatLe
  have hP : 0 ≤ s ^ (m + 1) * (1 - s) ^ m := mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)
  calc binomialUpperTail (m + 1) s
      ≤ ∑ i ∈ Finset.range (m + 1),
          (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ) * (s ^ (m + 1) * (1 - s) ^ m) := by
        unfold binomialUpperTail
        exact Finset.sum_le_sum hTermLe
    _ = (∑ i ∈ Finset.range (m + 1), (((2 * (m + 1) - 1).choose (m + 1 + i) : ℕ) : ℝ)) *
          (s ^ (m + 1) * (1 - s) ^ m) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_le_mul_of_nonneg_right hChooseSumLe hP
    _ ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) * (2 * (1 - s)) := by
        have h2 : 1 ≤ 2 * (1 - s) := by linarith
        have h0 : 0 ≤ 2 ^ (2 * m + 1) * (s ^ (m + 1) * (1 - s) ^ m) := mul_nonneg (by positivity) hP
        nlinarith
    _ = (4 * s * (1 - s)) ^ (m + 1) := by
        have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (2 * m + 1) * 2 := by
          rw [pow_succ (2 : ℝ) (2 * m), pow_mul, pow_succ]
          norm_num
          ring
        rw [mul_pow, mul_pow, h4]
        ring

theorem admissible_kappa_of_simple {n d : ℕ} {κ : ℝ} (h : ThueSiegelAdmissibleChernoff n d κ) : ThueSiegelAdmissible n d κ := by
  obtain ⟨hTwoLeKappa, hd⟩ := h
  refine ⟨hTwoLeKappa, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binomialUpperTail]
  have hKappaPos : 0 < κ := by linarith
  have hs0 : 0 ≤ 1 / κ := by positivity
  have hInvKappaLe : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hTwoLeKappa
  have hI := binomial_upper_tail_le_pow hn hs0 hInvKappaLe
  have hq : (4 * (1 / κ) * (1 - 1 / κ)) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  have hY : 0 < κ ^ (2 * n) := by positivity
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * binomialUpperTail n (1 / κ) ≤ d * ((4 * (κ - 1)) ^ n / κ ^ (2 * n)) := by
        rw [← hq]
        exact mul_le_mul_of_nonneg_left hI hDNonneg
    _ = d * (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by rw [mul_div_assoc]
    _ ≤ 1 := by rw [div_le_one hY]; exact hd

theorem admissibility_implies_binomial : admissibilityImpliesBinomial := by
  intro n d κ h
  rcases h with h | h
  · exact Or.inl (admissible_kappa_of_simple h)
  · exact Or.inr h

end ArithmeticCore.Roth2
