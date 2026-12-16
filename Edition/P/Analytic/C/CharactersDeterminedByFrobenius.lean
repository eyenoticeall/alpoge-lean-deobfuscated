/- Reading edition
P.M28534 · When do Frobenius values at unramified primes determine an abelian Galois character?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
let K, L : Type be number fields with [Algebra K L] (source line 15). The sole theorem
character_ext_of_frobenius_eq (w037997, source lines 17–31) assumes [IsGalois K L], abelianness
hab : ∀ a b : Gal(L/K), a * b = b * a, characters χ, χ' : Gal(L/K) →* ℂˣ, an ideal
a : Ideal (𝓞 K) with ha : a ≠ ⊥, and h asserting that for every maximal ideal p with ¬ a ≤ p and
¬ RayNormReciprocity.isRamifiedPrime (w507089.w988379, from P.M96595) K L p, χ and χ' agree on
RayNormReciprocity.arithmeticFrobeniusOrOne (v254319, from P.M96595) K L p. It concludes χ = χ'.

1. Reduce pointwise (source line 21). Apply MonoidHom.ext to fix an arbitrary g : Gal(L/K).
2. Realize a prime-to-order power of g (source line 22). Apply
   RayNormReciprocity.exists_unramified_prime_frobenius_power (w579633, from P.M01647) to obtain
   a maximal ideal q coprime to a (hcop) and unramified (hqUnramified, w092302), plus u : ℕ with
   Nat.Coprime u (orderOf g) (hu) and arithmeticFrobeniusOrOne K L q = g ^ u (hfrobEqPow,
   w613992).
3. Exclude divisibility by q (source lines 23–27). If a ≤ q, coprimality yields q = q ⊔ a = ⊤,
   contradicting hq.ne_top; thus ¬ a ≤ q (hna).
4. Recover χ g = χ' g (source lines 28–31). Specialize h to q and rewrite with hfrobEqPow to get
   χ (g ^ u) = χ' (g ^ u) (lines 28–29). Mathlib's exists_pow_eq_self_of_coprime gives m : ℕ
   with (g ^ u) ^ m = g (line 30), and map_pow yields χ g = χ' g (line 31).

Hitting a coprime power g ^ u (rather than g itself) suffices because χ is a homomorphism. The
hypothesis a ≠ ⊥ is essential: if a = ⊥, then a ≤ p holds for all p, so h is vacuous while
distinct characters exist (e.g. trivial and sign characters of Gal(ℚ(√2)/ℚ)).

Small cases. Taking a = ⊤ satisfies a ≠ ⊥ and ¬ ⊤ ≤ p for every maximal p, testing all
unramified primes. When K = L, Gal(L/K) is trivial and χ = χ' = 1.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.F.FrobeniusGeneratorPowersViaDensity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem character_ext_of_frobenius_eq [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ χ' : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ RayNormReciprocity.isRamifiedPrime K L p →
      χ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) = χ' (RayNormReciprocity.arithmeticFrobeniusOrOne K L p)) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨q, hq, hcop, hqUnramified, u, hu, hfrobEqPow⟩ := RayNormReciprocity.exists_unramified_prime_frobenius_power hab g ha
  have hna : ¬ a ≤ q := by
    intro hle
    have h1 : q ⊔ a = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_left.mpr hle] at h1
    exact hq.ne_top h1
  have key := h q hq hna hqUnramified
  rw [hfrobEqPow] at key
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hu
  rw [← hm, map_pow χ, map_pow χ', key]

end

end Deduction2.ZetaDivisibility.CoverStatement
