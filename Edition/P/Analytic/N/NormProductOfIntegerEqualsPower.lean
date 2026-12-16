/- Reading edition
P.M52720 · Why does ∏_{p ∈ S} absNorm(p)^{v_p(n)} equal n^[K : ℚ] when S contains all p ∣ n?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
let K : Type be a number field (source line 14). The sole theorem prod_absNorm_pow_valuation_eq
(w208118, source lines 16–49) takes a nonzero natural number n : ℕ (hn : n ≠ 0), a finset
S : Finset (Ideal (𝓞 K)) with hS : ∀ p ∈ S, p.IsMaximal, and
hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S, and proves
  ∏ p ∈ S, Ideal.absNorm p ^ primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p =
    n ^ Module.finrank ℚ K,
where RayNormReciprocity.NormIndex.primeMultiplicity (v490912, from P.M51919) is the multiplicity
in UniqueFactorizationMonoid.normalizedFactors.

1. Principal ideal and nonvanishing (source lines 22–25). Set N := Ideal.span {(n : 𝓞 K)} and
   deduce hNNeBot : N ≠ ⊥ (w595136) from hn via Ideal.span_singleton_eq_bot.
2. Norm of N (source lines 26–27). Compute Ideal.absNorm N = n ^ Module.finrank ℚ K using
   Ideal.absNorm_span_natCast and NumberField.RingOfIntegers.rank.
3. Prime-power factorization (source lines 28–33). Write N as the product of its
   normalizedFactors (hFactorsProdEqN, w728137, lines 28–29) and apply map_multiset_prod and
   Finset.prod_multiset_map_count to expand Ideal.absNorm N over (normalizedFactors N).toFinset
   (lines 30–33).
4. Extend the product to S (source lines 34–49). Unfold primeMultiplicity and apply
   Finset.prod_subset: every normalized factor p of N is prime and nonzero, hence maximal and
   contains (n : 𝓞 K), so p ∈ S by hnS (lines 38–46); every p ∈ S outside normalizedFactors N has
   count 0 and contributes Ideal.absNorm p ^ 0 = 1 (lines 47–49).

Note n is in ℕ (not ℤ), and hS (line 17) is not referenced in the proof body because non-maximal
ideals cannot occur in normalizedFactors N. The hypothesis n ≠ 0 is essential: for n = 0, N = ⊥
has empty normalizedFactors, giving LHS = 1 while 0 ^ [K : ℚ] = 0 (since [K : ℚ] ≥ 1).

Small cases. For n = 1, N = ⊤ and S = ∅ gives 1 = 1 ^ [K : ℚ]. For K = ℚ(i) ([K : ℚ] = 2) and
n = 2, (2) = (1 + i) ^ 2 with absNorm (1 + i) = 2, giving 2 ^ 2 = 4 = 2 ^ 2.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem prod_absNorm_pow_valuation_eq (n : ℕ) (hn : n ≠ 0) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal)
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) :
    ∏ p ∈ S, Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p =
      n ^ Module.finrank ℚ K := by
  classical
  set N : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)} with hN
  have hNNeBot : N ≠ ⊥ := by
    rw [hN, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hnorm : Ideal.absNorm N = n ^ Module.finrank ℚ K := by
    rw [hN, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hFactorsProdEqN : (UniqueFactorizationMonoid.normalizedFactors N).prod = N :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hNNeBot)
  have h1 : Ideal.absNorm N = ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors N).toFinset,
      Ideal.absNorm p ^ (UniqueFactorizationMonoid.normalizedFactors N).count p := by
    conv_lhs => rw [← hFactorsProdEqN]
    rw [map_multiset_prod, Finset.prod_multiset_map_count]
  rw [← hnorm, h1]
  simp only [RayNormReciprocity.NormIndex.primeMultiplicity]
  symm
  apply Finset.prod_subset
  · intro p hp
    rw [Multiset.mem_toFinset] at hp
    have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp0 : p ≠ ⊥ := hpr.ne_zero
    have hmax : p.IsMaximal :=
      (Ideal.isPrime_of_prime hpr).isMaximal hp0
    apply hnS p hmax
    have hdvd : p ∣ N := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    exact Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self _)
  · intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    simp [RayNormReciprocity.NormIndex.primeMultiplicity, Multiset.count_eq_zero.mpr hp]

end

end Deduction2.ZetaDivisibility.CoverStatement
