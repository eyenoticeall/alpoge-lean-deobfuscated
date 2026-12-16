/- Reading edition
P.M07319 (project-zeros) · When does an S-unit with zero S-valuations come from (𝓞 K)ˣ?

For a number field K, let S : Finset (Ideal (𝓞 K)) with hS : ∀ p ∈ S, p.IsMaximal, and let
V : Kˣ →* Multiplicative (S → ℤ) satisfy Multiplicative.toAdd (V u) p =
(primeMultiplicity K (Ideal.span {x}) p.1 : ℤ) (v490912, P.M51919) whenever x : 𝓞 K and u : Kˣ
satisfy (u : K) = (x : K). Then exists_unit_of_sUnit_valuation_trivial (w912772, source lines
35–106) shows that any y : Kˣ in sUnitSubgroup K S (w066961, P.M51919) with V y = 1 lifts to some
u : (𝓞 K)ˣ with ((u : 𝓞 K) : K) = (y : K).

Two private helpers eliminate normalized-factor counts of ideals in the Dedekind domain 𝓞 K:
- count_factors_span_eq_zero_of_not_mem (w354747, lines 17–24): if z ∉ P, then P does not appear in
  normalizedFactors (Ideal.span {z}), since a factor divides Ideal.span {z} and would force z ∈ P.
- count_factors_eq_zero_of_not_maximal (w925346, lines 26–33): if ¬ P.IsMaximal, then P does not
  appear in normalizedFactors I, since every normalized factor is prime and nonzero, hence maximal.

Proof of exists_unit_of_sUnit_valuation_trivial:
1. Write (y : K) = (a : K) / (b : K) with a, b : 𝓞 K and b ≠ 0 via IsFractionRing.div_surjective;
   y ≠ 0 forces a ≠ 0, so both Ideal.span {a} and Ideal.span {b} are nonzero (lines 42–56).
2. Express y = Units.mk0 a * (Units.mk0 b)⁻¹; since V is a homomorphism and V y = 1, obtain
   V (Units.mk0 a) = V (Units.mk0 b) (lines 57–62).
3. Compare normalizedFactors (Ideal.span {a}) and normalizedFactors (Ideal.span {b}) at every ideal
   P : Ideal (𝓞 K) (lines 63–98):
   - If P.IsMaximal and P ∈ S, apply the specification hV to a and b and match primeMultiplicity via
     V (Units.mk0 a) = V (Units.mk0 b) (lines 68–74).
   - If P.IsMaximal and P ∉ S, y ∈ localCongruenceSubgroup K P 0 gives x, z ∉ P with (y : K) * z = x
     via mem_localCongruence_iff (w306059, P.M45720), hence a * z = b * x by injectivity of
     algebraMap (𝓞 K) K and Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x}. Both
     x and z are nonzero (since 0 ∈ P), and count_factors_span_eq_zero_of_not_mem drops their counts
     at P after normalizedFactors_mul (lines 75–97).
   - If ¬ P.IsMaximal, both counts are 0 by count_factors_eq_zero_of_not_maximal (line 98).
4. Equal normalized factors yield Associated (Ideal.span {a}) (Ideal.span {b}), hence
   Ideal.span {b} = Ideal.span {a} (since 1 is the only unit of Ideal (𝓞 K)). By
   Ideal.span_singleton_eq_span_singleton, b * w = a for some w : (𝓞 K)ˣ, so (w : K) = a / b = y
   (lines 99–106).

Boundary cases: S may be empty (the P ∈ S branch is vacuous). The hypothesis hS in line 35 is not
referenced in the proof body; the sibling helper P.M53333 needs it to build V for the caller
P.M26586. In the first helper, z ∉ P implies z ≠ 0 and P need not be prime; in the second helper,
I may be ⊥ or ⊤. Because V maps into Multiplicative (S → ℤ), V y = 1 means every S-coordinate of
toAdd (V y) equals 0.

Small-case check: for K = ℚ, S = {Ideal.span {2}}, and y = -1 = (-6) / 6, the 2-adic count vanishes
(V y = 1) and y lifts to u = -1 ∈ ℤˣ; for y = 2, toAdd (V 2) (Ideal.span {2}) = 1 ≠ 0 and no lift
exists in ℤˣ.

Used directly only by P.M26586 (line 160) to pull a valuation-trivial S-unit root into (𝓞 K)ˣ.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem count_factors_span_eq_zero_of_not_mem (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem count_factors_eq_zero_of_not_maximal (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have hFactorNeZero := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime hFactorNeZero).mp hpr).isMaximal hFactorNeZero

theorem exists_unit_of_sUnit_valuation_trivial (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S) (hVOne2 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbKNeZero : (b : K) ≠ 0 := by exact_mod_cast hbNeZero
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have hSpanANeBot : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hSpanBNeBot : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hyEqUnits : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) hbKNeZero)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have hVUnitsEq : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) hbKNeZero) := by
    rw [hyEqUnits, map_mul, map_inv, mul_inv_eq_one] at hVOne2
    exact hVOne2
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases hPIsMaximal : P.IsMaximal
    · by_cases hPMemS : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, hPMemS⟩
        have h2 := hV b (Units.mk0 (b : K) hbKNeZero) rfl ⟨P, hPMemS⟩
        rw [hVUnitsEq, h2] at h1
        have h3 : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {b}) P = RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold RayNormReciprocity.NormIndex.primeMultiplicity at h3
        convert h3.symm
      · have : P.IsPrime := hPIsMaximal.isPrime
        have hyMem : y ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K P 0 := by
          simp only [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf] at hy
          exact hy P ⟨hPIsMaximal, hPMemS⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff P 0 y).mp hyMem
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have hMapBNeZero : algebraMap (𝓞 K) K b ≠ 0 := hbKNeZero
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have hzNeZero : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have hSpanZNeBot : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hSpanXNeBot : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul hSpanANeBot hSpanZNeBot,
          UniqueFactorizationMonoid.normalizedFactors_mul hSpanBNeBot hSpanXNeBot, Multiset.count_add,
          count_factors_span_eq_zero_of_not_mem z P hz, count_factors_span_eq_zero_of_not_mem x P hx,
          add_zero] at hc
        exact hc
    · rw [count_factors_eq_zero_of_not_maximal _ P hPIsMaximal, count_factors_eq_zero_of_not_maximal _ P hPIsMaximal]
  have hSpanAssoc : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hSpanANeBot hSpanBNeBot).mpr hfac
  have hSpanEq : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp hSpanAssoc).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hSpanEq
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end Deduction2.ZetaDivisibility.CoverStatement
