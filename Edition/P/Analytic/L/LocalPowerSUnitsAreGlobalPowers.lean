/- Reading edition
P.M70874 · Why is an S-unit that is locally an n-th power on S a global n-th power?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement, v648205.w538264.w107924,
source line 14), let `K : Type` be a number field (line 20). This module assembles P.M54757,
P.M58947, P.M93762, P.M93354, P.M55820, and P.M25860 (lines 7–12). The theorem
`sUnit_inf_congruence_le_powers` (w512313, source lines 22–73) assumes `n : ℕ` with `hn : 3 ≤ n`,
`hζ : IsPrimitiveRoot ζ n` (`ζ : K`), `S : Finset (Ideal (𝓞 K))` of maximal ideals (`hS`),
`hPrimeSet : HasSupportedIdealRepresentatives K (· ∈ S)` (w853607, P.M51919), `hnS` (every maximal
ideal containing `(n : 𝓞 K)` lies in `S`), and `k : ℕ` with
`hk : ∀ p ∈ S, 2 * primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k` (v490912), and proves
  sUnitSubgroup K S ⊓ (nthPowerSubgroup K n ⊔ localCongruenceInter K S k) ≤ nthPowerSubgroup K n
(w066961, w223195, w728110, from P.M51919 and P.M63431).

1. Form the cyclic Kummer extension (lines 28–34): take `u` in `sUnitSubgroup K S` (`hu1`) and in
   `nthPowerSubgroup K n ⊔ localCongruenceInter K S k` (`hu2`, lines 28–30), and note `0 < n` from
   `3 ≤ n` (line 31). `exists_kummer_extension` (w595574, P.M54757, line 32) yields a Galois number
   field extension `L/K` with `IsKummerGenerated K n L {u}` (line 33), and
   `isCyclic_gal_of_single_generator` (w454474, P.M58947, line 34) shows `IsCyclic Gal(L/K)`.
2. Unramified everywhere with trivial Frobenius on `S` (lines 35–56): for each `p ∈ S`, projecting
   `localCongruenceInter K S k` via `iInf₂_le` gives
   `u ∈ nthPowerSubgroup K n ⊔ localCongruenceSubgroup K p k` (lines 35–40). For any maximal ideal
   `p` of `𝓞 K` (lines 41–54): if `p ∈ S`, `unramified_frobenius_eq_one_of_local_power` (w875656,
   P.M93354, line 44) gives `¬ isRamifiedPrime K L p` using `hk p hpS`; if `p ∉ S`, `hnS` gives
   `(n : 𝓞 K) ∉ p` (line 45) and `hu1` gives `u ∈ localCongruenceSubgroup K p 0` (lines 47–54), so
   `not_ramified_of_coprime_unit_generators` (w284870, P.M93762, line 46) gives
   `¬ isRamifiedPrime K L p`. Taking the second component of P.M93354 gives
   `arithmeticFrobeniusOrOne K L p = 1` for every `p ∈ S` (lines 55–56).
3. Collapse `L` to `K` (lines 57–58): `isComplex_of_primitiveRoot_three_le` (w812139, P.M55820)
   shows every infinite place of `K` is complex (the sole point where `3 ≤ n` rather than `0 < n`
   is used), and `finrank_eq_one_of_unramified_of_frob_eq_one` (v779947, P.M25860) gives
   `Module.finrank K L = 1`.
4. Extract a global `n`-th root in `Kˣ` (lines 59–73): pick `α : L` with `α ^ n = algebraMap K L u`
   (line 59). Because `finrank K L = 1`, `⊥ = ⊤` as `K`-subalgebras of `L`, so
   `α = algebraMap K L a` for some `a : K` (lines 60–62). Injectivity of `algebraMap K L` gives
   `a ^ n = (u : K)` (lines 63–66); since `u ≠ 0` and `n ≠ 0`, `a ≠ 0` (lines 67–70), and
   `Units.mk0 a ha : Kˣ` witnesses `u ∈ nthPowerSubgroup K n` (lines 71–73).

Small-case check and boundaries: `u = 1` lies trivially in both sides. The bound `3 ≤ n` cannot be
lowered to `n = 2`: take `K = ℚ(√21)` (`ζ = −1`, class number `1`, `disc = 21`, `(2)` inert,
`(7) = p₇ ^ 2` with `p₇ = (7, √21)`), `S = {(2), p₇}`, `k = 3` (since `v_{(2)}(2) = 1` and
`v_{p₇}(2) = 0`), and the `S`-unit `u = −7`. At `(2)`, `−7 − 1 = −8 ∈ (2) ^ 3`; at `p₇`,
`−7 = (√21 / 12) ^ 2 * (−48)` with `−48 − 1 = −49 ∈ p₇ ^ 4 ⊆ p₇ ^ 3` and `−48 ∉ p₇`; yet `−7` is
not a square in `ℚ(√21)` (it is negative at the real places).

Imported only by P.M16968 (KummerRealizationAvoidingPrimes), which uses it to equate the pullbacks
of `nthPowerSubgroup K n ⊔ localCongruenceInter K S k` and `nthPowerSubgroup K n` to
`sUnitSubgroup K S` once `k ≥ 1 + 2 * ∑_{p ∈ S} v_p(n)`.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.E.ExistenceOfKummerExtensions
import P.Analytic.S.SingleGeneratorKummerIsCyclic
import P.Analytic.K.KummerUnramifiedAtCoprimePrimes
import P.Analytic.K.KummerPrimeSplitsCompletely
import P.Analytic.P.PrimitiveRootForcesComplexPlaces
import P.Analytic.U.UnramifiedCyclicSplittingExtensionIsTrivial

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem sUnit_inf_congruence_le_powers {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hPrimeSet : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    RayNormReciprocity.NormIndex.sUnitSubgroup K S ⊓ (nthPowerSubgroup K n ⊔ localCongruenceInter K S k) ≤ nthPowerSubgroup K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have hNPos : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := exists_kummer_extension hNPos hζ {u}
  have hL' : IsKummerGenerated K n L {u} := by simpa using hL
  have hcyc := isCyclic_gal_of_single_generator hNPos hζ hL'
  have hloc : ∀ p ∈ S, u ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
    intro p hp
    have hle : localCongruenceInter K S k ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      unfold localCongruenceInter
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have hAllUnramified : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (unramified_frobenius_eq_one_of_local_power hNPos hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine not_ramified_of_coprime_unit_generators hNPos hζ hL' p hp hnp ?_
      intro v hVInSingleton
      rw [Set.mem_singleton_iff] at hVInSingleton
      subst hVInSingleton
      unfold RayNormReciprocity.NormIndex.sUnitSubgroup at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have hFrobEqOneOnS : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1 := fun p hp =>
    (unramified_frobenius_eq_one_of_local_power hNPos hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    finrank_eq_one_of_unramified_of_frob_eq_one hcyc (isComplex_of_primitiveRoot_three_le hn hζ) hAllUnramified S hS hPrimeSet hFrobEqOneOnS
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have hAlphaMemBot : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hAlphaMemBot
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end Deduction2.ZetaDivisibility.CoverStatement
