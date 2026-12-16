/- Reading edition
P.M73752 · How does a Galois character's realizing Hecke character behave at primes and powers?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
let K, L : Type be number fields with [Algebra K L] and [IsGalois K L] (source lines 14–15). For
χ : Gal(L/K) →* ℂˣ, let c denote Chebotarev.realizingHeckeCharacter (w043416, from P.M71685)
exists_character_of_extension (w302545, from P.M38374) χ.

Private helpers (source lines 17–38):
- exists_maximal_over2 (w370390, lines 17–22, omitting [NumberField K] [NumberField L]
  [IsGalois K L]): for maximal p : Ideal (𝓞 K), picks maximal Q : Ideal (𝓞 L) (hQMaximal2,
  w544475) with Q.under (𝓞 K) = p via Ideal.exists_maximal_ideal_liesOver_of_isIntegral.
- realization_eq_frobenius_value (w630008, lines 24–38): for maximal Q over K and σ : Gal(L/K)
  with IsArithFrobAt (𝓞 K) σ Q, shows c.toFun (Q.under (𝓞 K)) = (χ σ : ℂ) whenever
  c.toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥, splitting on the defining specification
  of exists_character_of_extension (if trivial on inertia, return χ σ; else 0).

Public theorems (source lines 40–91):
1. realization_eq_at_unramified (w381156, lines 40–50). Given abelianness hab, χ, maximal p, and
   hUnramified2 (w092302) : ¬ RayNormReciprocity.isRamifiedPrime (w988379, from P.M96595) K L p,
   proves c.toFun p = (χ (arithmeticFrobeniusOrOne (v254319) K L p) : ℂ). Picks maximal Q over p
   (line 44), applies inertia_eq_bot_of_unramified (w715210, from P.M46765; giving hQInertiaBot,
   w660186, line 46) and isArithFrob_frobenius (w015166, from P.M46765, line 47), and invokes
   realization_eq_frobenius_value on the Or.inr branch (lines 48–50).
2. isRamified_of_modulus_le (w283224, lines 52–65). Given hab, χ, maximal p, and c.modulus ≤ p,
   proves isRamifiedPrime K L p. Assuming ¬ isRamifiedPrime (hUnramified2, line 55), gives
   hpNeBot : p ≠ ⊥ (w713276, line 56), makes c.toFun p a unit hence nonzero via step 1
   (lines 57–60), gets IsCoprime p c.modulus from c.eq_zero_iff (lines 61–63), and contradicts
   hp.ne_top via c.modulus ≤ p (lines 64–65).
3. realization_pow_eq_one (w066837, lines 67–91). Given n : ℕ (neither n > 0 nor hab assumed)
   with hn : ∀ σ : Gal(L/K), σ ^ n = 1, χ, and I : Ideal (𝓞 K) with I ≠ ⊥ and
   IsCoprime I c.modulus, proves c.toFun I ^ n = 1. First handles maximal p with c.toFun p ≠ 0
   via exists_maximal_over2, IsArithFrobAt.exists_of_isInvariant, and the Or.inl branch of
   realization_eq_frobenius_value (lines 71–78); then applies
   UniqueFactorizationMonoid.induction_on_prime to I (lines 79–91), using c.map_top on ⊤ and
   c.map_mul on p * a (with hCoprimeMod w824370 and hpMax w527694).

Small cases. In theorem 3, n = 0 holds trivially (σ ^ 0 = 1 and x ^ 0 = 1), and I = ⊤ gives
1 ^ n = 1; coprimality is required because c.toFun I = 0 when ¬ IsCoprime I c.modulus (so
0 ^ n = 0 ≠ 1 for n > 0). Theorems 1–2 need hab so arithmeticFrobeniusOrOne satisfies
IsArithFrobAt at Q.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.G.GaloisCharacterRealization

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma exists_maximal_over2 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, hQMaximal2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, hQMaximal2, hQ.over.symm⟩

private lemma realization_eq_frobenius_value (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (exists_character_of_extension K L χ).choose_spec.1 Q σ hσ
  change (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem realization_eq_at_unramified (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hUnramified2 : ¬ RayNormReciprocity.isRamifiedPrime K L p) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun p = (χ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) : ℂ) := by
  obtain ⟨Q, hQMaximal2, hQ⟩ := exists_maximal_over2 (L := L) p hp
  have := hQMaximal2
  have hQInertiaBot := RayNormReciprocity.inertia_eq_bot_of_unramified hUnramified2 Q hQ
  have hfr := RayNormReciprocity.isArithFrob_frobenius hab hp hUnramified2 Q hQ
  have h := realization_eq_frobenius_value χ Q _ hfr (Or.inr hQInertiaBot)
  rw [hQ] at h
  exact h

theorem isRamified_of_modulus_le (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus ≤ p) : RayNormReciprocity.isRamifiedPrime K L p := by
  by_contra hUnramified2
  have hpNeBot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := realization_eq_at_unramified hab χ p hp hUnramified2
  have h0 : (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus := by
    by_contra h
    exact h0 (((Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).eq_zero_iff p hpNeBot).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem realization_pow_eq_one {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus) :
    (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun I ^ n = 1 := by
  set c := Chebotarev.realizingHeckeCharacter (K := K) (L := L) exists_character_of_extension χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, hQMaximal2, hQ⟩ := exists_maximal_over2 (L := L) p hp
    have := hQMaximal2
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := realization_eq_frobenius_value χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have hCoprimeMod : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpMax : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p hpMax hcp, ih ha hCoprimeMod, one_mul]

end

end Deduction2.ZetaDivisibility.CoverStatement
