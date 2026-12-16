/- Reading edition
P.M53333 (project-zeros) · How is the S-adic valuation homomorphism Kˣ →* Multiplicative (S → ℤ) built?

For a number field K and a finite set S : Finset (Ideal (𝓞 K)) with hS : ∀ p ∈ S, p.IsMaximal,
exists_sValuation_hom (w121735, source lines 16–50) produces a monoid homomorphism
V : Kˣ →* Multiplicative (S → ℤ) such that whenever x : 𝓞 K and u : Kˣ satisfy (u : K) = (x : K)
and p : S, Multiplicative.toAdd (V u) p = (primeMultiplicity K (Ideal.span {x}) p.1 : ℤ), where
primeMultiplicity (v490912, P.M51919) counts p.1 in UniqueFactorizationMonoid.normalizedFactors.

1. Lift each p : S to w p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) using hS and p.1 ≠ ⊥ (from
   Ring.ne_bot_of_isMaximal_of_not_isField and RingOfIntegers.not_isField K), and record that the
   principal fractional ideal spanSingleton (u : K) is nonzero for every u : Kˣ (lines 20–24).
2. Define V via MonoidHom.mk' sending u to Multiplicative.ofAdd (fun p => FractionalIdeal.count K
   (w p) (spanSingleton (u : K))). Multiplicativity reduces coordinatewise to
   spanSingleton_mul_spanSingleton and FractionalIdeal.count_mul (lines 25–33).
3. Given (u : K) = (x : K), deduce x ≠ 0 from u.ne_zero and hence Ideal.span {x} ≠ 0 (lines 35–40).
   Rewrite spanSingleton (u : K) via FractionalIdeal.coeIdeal_span_singleton and evaluate with
   FractionalIdeal.count_coe (lines 41–42), then unfold primeMultiplicity and identify the
   Associates.mk factor count with Multiset.count in normalizedFactors (lines 43–50).

Convention and boundary cases: V uses the additive exponent convention (positive at zeros, negative
at poles), wrapped in Multiplicative so that V (a * b) = V a * V b corresponds to addition in S → ℤ.
S may be empty (S → ℤ is trivial and V is constantly 1). Unlike P.M07319, hS is actively used here
to form HeightOneSpectrum. For x ∈ (𝓞 K)ˣ, Ideal.span {x} = ⊤ gives multiplicity 0 at every p ∈ S.
The theorem states the multiplicity formula only for integral u with (u : K) = (x : K), though
multiplicativity extends it immediately to fractions (x : K) / (y : K).

Small-case check: for K = ℚ and S = {Ideal.span {2}, Ideal.span {3}}, u = 12 = 2 ^ 2 * 3 maps to
(2) ↦ 2, (3) ↦ 1, while u = 3 / 4 = 2 ^ (-2) * 3 maps to (2) ↦ -2, (3) ↦ 1.

Used directly only by P.M26586 (line 42) to construct the S-unit valuation lattice Λ.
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

theorem exists_sValuation_hom (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ V : Kˣ →* Multiplicative (S → ℤ), ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {x}) p.1 : ℤ) := by
  classical
  let w : S → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun p =>
    ⟨p.1, (hS p.1 p.2).isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField (hS p.1 p.2) (RingOfIntegers.not_isField K)⟩
  have hSpanUnitNeZero : ∀ u : Kˣ, FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) ≠ 0 := fun u =>
    FractionalIdeal.spanSingleton_eq_zero_iff.not.mpr u.ne_zero
  refine ⟨MonoidHom.mk' (fun u : Kˣ => Multiplicative.ofAdd (fun p : S =>
      FractionalIdeal.count K (w p) (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (u : K)))) ?_, ?_⟩
  · intro a b
    apply Multiplicative.toAdd.injective
    funext p
    simp only [Units.val_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K (w p) (hSpanUnitNeZero a) (hSpanUnitNeZero b)]
  · intro x u hXU p
    have hx : x ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [hXU]; simp)
    have hSpanXNeZero : Ideal.span {x} ≠ 0 := by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hx
    rw [MonoidHom.mk'_apply, toAdd_ofAdd]
    rw [hXU, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K (w p) hSpanXNeZero]
    unfold RayNormReciprocity.NormIndex.primeMultiplicity
    congr 1
    show (Associates.mk p.1).count (Associates.mk (Ideal.span {x})).factors = _
    rw [Associates.factors_mk _ hSpanXNeZero,
      Associates.count_some (Associates.irreducible_mk.mpr (w p).irreducible),
      ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors',
      UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 K)))]

end

end Deduction2.ZetaDivisibility.CoverStatement
