/- Reading edition
P.M18136 · Why does the Hecke realization of each abelian Galois character divide ζ_L?

In project-zeros (namespace Deduction2.ZetaDivisibility, v648205.w538264, source line 11), let
`L/K` be a Galois extension of number fields (`K, L : Type`) with abelian Galois group (`hab`).
Assuming `hr : galoisCharacterRealization` (w590000, P.M33870) and `hhk : heckeAnalyticContinuation`
(w632576), `realization_dividesDedekindZeta` (w414495, source lines 17–59) proves that for every
`ψ : Gal(L/K) →* ℂˣ`, `dividesDedekindZeta (Chebotarev.realizingHeckeCharacter hr ψ) L` holds
(w305961, P.M60344, line 4; w043416, P.M71685, line 5): its pole-removed `L`-function `f` is
entire and satisfies `f s * g s = E s * ((s - 1) * dedekindZeta L s)` for `1 < s.re`, with `g`
and `E` entire and `E s ≠ 0` on `0 < s.re`.

1. Trivial character is principal (lines 21–36): `UniqueFactorizationMonoid.induction_on_prime` on
   nonzero `I : Ideal (𝓞 K)` (lines 24–34) shows `(realizingHeckeCharacter hr 1).toFun I = 1`,
   using `map_top` on units (lines 26–28) and `realizing_trivial_toFun_eq_one` (w337786, P.M67685,
   line 6) on primes (lines 29–34). Hence `(realizingHeckeCharacter hr 1).isPrincipal2`
   (lines 35–36, v137734).
2. Principality dichotomy (lines 37–44): combining step 1 with `realizing_character_not_principal`
   (w617668, P.M08902, line 7) gives `(realizingHeckeCharacter hr χ).isPrincipal2 ↔ χ = 1` for
   every `χ : Gal(L/K) →* ℂˣ`.
3. Pole-removed entire factors (lines 45–48): `Chebotarev.galoisCharacters K L` (w203552) contains
   every `χ` (lines 45–47). `exists_entire_pole_removed_lSeries` (w434814, P.M48102, line 9)
   chooses entire `F χ : ℂ → ℂ` equal to `(if isPrincipal2 then s - 1 else 1) * L(s, χ)` for
   `1 < s.re` (line 48).
4. Divisibility witness (lines 49–59): pick `f := F ψ`, `E := fun _ => 1`, and
   `g s := ∏ χ ∈ (galoisCharacters K L).erase ψ, F χ s` (entire by `Differentiable.fun_finsetProd`,
   lines 49–51). For `1 < s.re`, `F ψ s * g s` recombines into the full product over
   `galoisCharacters K L` (line 53), splits into the product of pole factors times
   `∏ χ, L(s, χ) = dedekindZeta L s` (`dedekindZeta_eq_prod_heckeLSeries`, w249794, P.M90985,
   line 8, applied at line 55), and collapses `∏ χ, (if χ = 1 then s - 1 else 1)` to `s - 1` by
   step 2 (lines 57–59).

Small-case check and boundaries: for `L = K` (`Gal = {1}`, `ψ = 1`), `erase 1 = ∅`, so `g = 1`,
`E = 1`, and `f s = (s - 1) * dedekindZeta K s`. For quadratic `L/K` (`Gal = {1, ψ}`, `ψ ≠ 1`),
`F 1` supplies the sole `s - 1` factor and `F ψ * F 1 = (s - 1) * dedekindZeta L`. Note `hr` and
`hhk` are passed as explicit hypotheses (discharged in P.M58811), and `hab` is required by
P.M08902 and P.M90985.

Imported only by P.M58811 (EveryHeckeCharacterDividesSomeZeta).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.N.NontrivialCharacterRealizationNonprincipal
import P.Analytic.D.DedekindZetaHeckeFactorization
import P.Analytic.E.EntireContinuationOfHeckeLSeries

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem realization_dividesDedekindZeta {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : galoisCharacterRealization)
    (hhk : heckeAnalyticContinuation) (ψ : Gal(L/K) →* ℂˣ) : dividesDedekindZeta (Chebotarev.realizingHeckeCharacter hr ψ) L := by
  classical
  have hIdealMapOne : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact Chebotarev.realizing_trivial_toFun_eq_one (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have hTrivialChar : (Chebotarev.realizingHeckeCharacter hr (1 : Gal(L/K) →* ℂˣ)).isPrincipal2 :=
    fun I hI _ => hIdealMapOne I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (Chebotarev.realizingHeckeCharacter hr χ).isPrincipal2 ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra hChiNeOne
      exact Chebotarev.realizing_character_not_principal hr hab hChiNeOne h
    · rintro rfl
      exact hTrivialChar
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ Chebotarev.galoisCharacters K L := by
    intro χ
    simp [Chebotarev.galoisCharacters]
  choose F hFEntire hF using fun χ : Gal(L/K) →* ℂˣ => exists_entire_pole_removed_lSeries hhk (Chebotarev.realizingHeckeCharacter hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (Chebotarev.galoisCharacters K L).erase ψ, F χ s, hFEntire ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => hFEntire χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (Chebotarev.galoisCharacters K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← Chebotarev.dedekindZeta_eq_prod_heckeLSeries hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (Chebotarev.galoisCharacters K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end Deduction2.ZetaDivisibility
