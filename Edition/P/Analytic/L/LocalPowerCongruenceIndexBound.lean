/- Reading edition
P.M15558 · How large is the index of (Kˣ)ⁿ ⊔ localCongruenceSubgroup K p k in Kˣ?

In project-zeros, let K be a number field, let n : ℕ with 0 < n (hn), let ζ : K satisfy
IsPrimitiveRoot ζ n (hζ), let p : Ideal (𝓞 K) be maximal (hp), and let k : ℕ satisfy the strict
inequality v < k (hk), where v := primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p (P.M51919, line
43). Writing U_{p,k} := localCongruenceSubgroup K p k (P.M51919, line 20), the sole theorem
local_power_congruence_index_le (w647300, source lines 22–49) proves that the join
nthPowerSubgroup K n ⊔ U_{p,k} (P.M63431, line 15) satisfies
  (nthPowerSubgroup K n ⊔ U_{p,k}).index ≠ 0  ∧  index ≤ n² · Ideal.absNorm p ^ v.
Strictness of hk forces k ≥ 1, though P.M74590 (called on source line 42 here) needs only
the non-strict inequality hk.le (v ≤ k).

1. Subgroup nesting and integral root of unity (source lines 29–34). Apply P.M45720's
   localCongruence_antitone (w036480, line 48) to 0 ≤ k to get U_{p,k} ≤ U_{p,0}. Using
   hζ.isIntegral hn and injectivity of 𝓞 K → K, view ζ as a primitive n-th root of unity in 𝓞 K.
2. Valuation and residue homomorphisms (source lines 35–40). P.M30759's
   exists_valuation_hom_ker_le_units (w836323, line 15) produces g : Kˣ →* Multiplicative ℤ with
   g.ker ≤ U_{p,0}. P.M51364's exists_units_quotient_hom_ker_le (w280025, line 26) produces
   f : U_{p,0} →* (𝓞 K ⧸ p^k)ˣ with f.ker ≤ U_{p,k}.subgroupOf U_{p,0}. Since p is maximal and
   𝓞 K is not a field, p^k ≠ ⊥, so 𝓞 K ⧸ p^k and its unit group are finite.
3. Index inside the p-units (source lines 41–42). P.M33095's index_power_sup_le_card_torsion
   (w162169, line 12) shows that (U_{p,0})ⁿ ⊔ U_{p,k}.subgroupOf U_{p,0} has nonzero index in
   U_{p,0} at most Nat.card {x : (𝓞 K ⧸ p^k)ˣ // x^n = 1}. P.M74590's card_roots_quotient_pow_le
   (v082852, line 15), invoked with hk.le, bounds that count by n · Ideal.absNorm p ^ v.
4. Lift from U_{p,0} to Kˣ (source lines 43–49). P.M28751's index_power_sup_le_mul_of_ker_le
   (w390380, line 12) transfers nonzero index across g at a multiplicative factor of at most n,
   giving n · (n · Ideal.absNorm p ^ v) = n² · Ideal.absNorm p ^ v.

Sanity check: take K = ℚ, n = 2, ζ = −1, and p = (2) (v = 1, absNorm p = 2). The bound is
2² · 2¹ = 8. For k = 3, every element of ℚˣ is 2^m · u (u odd), and every odd square is 1 mod 8,
so the quotient has size 2 · |(ℤ/8ℤ)ˣ| = 2 · 4 = 8 ≤ 8 (tight). For k = 2 (still 1 < 2), the
quotient has size 2 · |(ℤ/4ℤ)ˣ| = 4 ≤ 8.

Used by 1 internal module (P.M47437) and 1 direct external project-zeros module (P.M16968).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.P.PrimeValuationKernelInLocalUnits
import P.Analytic.R.ReductionOfLocalUnitsModuloPrimePower
import P.Analytic.P.PowerIndexBoundByTorsionCount
import P.Analytic.N.NthRootsModuloPrimePowerCount
import P.Analytic.P.PowerIndexBoundThroughValuationKernel
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem local_power_congruence_index_le {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index ≠ 0 ∧
      (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have hAtKLeAtZero : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 :=
    RayNormReciprocity.NormIndex.localCongruence_antitone p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := LocalUnitReduction.exists_valuation_hom_ker_le_units p hp
  obtain ⟨f, hf⟩ := LocalUnitReduction.exists_units_quotient_hom_ker_le p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := LocalUnitReduction.index_power_sup_le_card_torsion n f _ hf
  have h3 := LocalUnitReduction.card_roots_quotient_pow_le hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := LocalUnitReduction.index_power_sup_le_mul_of_ker_le hn g _ _ hg hAtKLeAtZero h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).subgroupOf (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end Deduction2.ZetaDivisibility.CoverStatement
