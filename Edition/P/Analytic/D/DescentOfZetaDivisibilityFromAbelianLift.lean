/- Reading edition
P.M13969 · Why does ζ_M-divisibility descend from an abelian base change c' to c?

In project-zeros (namespace Deduction2.ZetaDivisibility, v648205.w538264, source line 16), let
`K'/K` be a Galois extension of number fields (`K, K' : Type`, line 70) with abelian Galois group
(`hab`). `dividesDedekindZeta_of_lift` (w506445, source lines 73–148) assumes
`hr : galoisCharacterRealization` (w590000), `hhk : heckeAnalyticContinuation` (w632576),
`c : HeckeCharacter K`, a lift `c' : HeckeCharacter K'` with
`hc' : ∀ I, c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I)`, and a number field `M : Type` with
`h : dividesDedekindZeta c' M` (w305961, P.M60344, line 4), and proves `dividesDedekindZeta c M`.

Private helpers (lines 22–68): `coprimeLogCoeff c T n` (w657416, lines 22–24) is
`c.twistedMangoldt n / (Real.log n : ℂ)` (v471415) if no `ℓ ∈ T` divides `n`, else `0`.
`norm_div_log_le` (w789209, lines 26–34) gives `‖x / Real.log n‖ ≤ (Real.log 2)⁻¹ * ‖x‖` for all
`x : ℂ` and `n : ℕ` (for `n ∈ {0, 1}`, `Real.log n = 0` and Lean's `x / 0 = 0`, lines 29–30; for
`n ≥ 2`, `0 < Real.log 2 ≤ Real.log n`, lines 31–34). `lseriesSummable_of_norm_le_mul` (w719890,
lines 36–45) and `lseriesSummable_coprimeLogCoeff` (w822748, lines 47–55) compare with
`c.twistedMangoldt_summable hs` (w315403) to give `LSeriesSummable (coprimeLogCoeff c T) s` for
`1 < s.re`. `exists_prime_factor_mem_of_maximal` (w332069, lines 57–68) finds a rational prime
`ℓ ∈ (Ideal.absNorm p).primeFactors` inside any maximal ideal `p` (since `0 < Ideal.absNorm p ∈ p`).

1. Twists, bad rational primes, and entire factors (lines 78–94): `exists_product_character`
   (w981994, P.M43566, line 78) builds twists `d χ` with
   `(d χ).toFun = c.toFun * (realizingHeckeCharacter hr χ).toFun`. Let `R` be the finite set of
   ramified maximal ideals of `K'/K` (`exists_finset_ramified_primes`, w613759, line 79) and
   `T := R.biUnion fun p => (Ideal.absNorm p).primeFactors` (line 80); `T` consists of primes
   (lines 81–84) and meets every ramified maximal `p` by `w332069` (lines 85–89). Using
   `exists_entire_factor_removing_primes` (w454555, P.M03360, lines 90–91) and
   `exists_entire_pole_removed_lSeries` (w434814, P.M48102, lines 92–93), pick entire removers
   `A'`, `A χ` (nonvanishing on `0 < s.re`) and entire pole-removed `L`-functions `f'`, `F χ`.
   Unpack `h` into `(f, E, g)` (line 94).
2. Matching log coefficients and poles (lines 95–104): `mangoldt_lift_eq_sum_twists` (w621119,
   P.M82430, line 100) gives `coprimeLogCoeff c' T = ∑ χ, coprimeLogCoeff (d χ) T` pointwise
   (lines 95–103; both sides are `0` when some `ℓ ∈ T` divides `n`). `card_principal_twists_eq`
   (w533976, P.M28445, line 104) gives that the count of principal `d χ` in
   `galoisCharacters K K'` (w203552) equals `if c'.isPrincipal2 then 1 else 0`.
3. Product identity on `1 < s.re` (lines 105–121): summing via `LSeries_sum` and
   `lseriesSummable_coprimeLogCoeff` (lines 115–118), exponentiating, and matching the `s - 1`
   factor counts via line 104 yields `A' s * f' s = ∏ χ ∈ galoisCharacters K K', (A χ s * F χ s)`.
4. Descending to `c` (lines 122–148): `realizing_trivial_toFun_eq_one` (w337786, P.M67685) gives
   `c.toFun p = (d 1).toFun p` at all maximal `p` (lines 123–128), so
   `dividesDedekindZeta_of_eq_away_from` (w759860, P.M91847) at modulus `⊤` reduces to
   `dividesDedekindZeta (d 1) M` (line 129). Witness this with
   `(F 1, A' * E, (∏ χ, A χ) * (∏ χ ≠ 1, F χ) * g)` (lines 130–132): all three are entire
   (lines 133–138), `A' s * E s ≠ 0` on `0 < s.re` (line 132), and for `1 < s.re` (where
   `f' s = f s`, line 140), splitting off `χ = 1` from `hProductIdentity` (lines 141–142) gives
   `F 1 s * ((∏ χ, A χ s) * (∏ χ ≠ 1, F χ s) * g s) = A' s * E s * ((s - 1) * dedekindZeta M s)`
   (lines 143–148).

Small-case check and boundaries: for `K' = K` (`R = T = ∅`, `galoisCharacters = {1}`), the product
over `χ ≠ 1` is `1` and `F 1 * (A 1 * g) = A' * E * (s - 1) * ζ_M`. For quadratic `K'/K` with `c`
non-principal whose lift `c'` is principal, `d χ₀` absorbs the sole `s - 1` factor of `f'`, while
`F 1` carries `1`. Note `A'`'s nonvanishing on `0 < s.re` is needed so `A' * E ≠ 0` there, whereas
`A χ` only needs to be entire (its nonvanishing `hANe` at line 91 is unused) since `A χ` enters the
cofactor, not `E`.

Imported only by P.M58811 (EveryHeckeCharacterDividesSomeZeta).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.Z.ZetaDivisibilityAwayFromFiniteSet
import P.Analytic.E.EntireContinuationOfHeckeLSeries
import P.Analytic.R.RemovingFinitelyManyEulerFactors
import P.Analytic.P.ProductOfHeckeCharacters
import P.Analytic.T.TwistedMangoldtDecompositionInLift
import P.Analytic.C.CountingPrincipalTwists
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.T.TrivialCharacterRealizesDedekindZeta
import P.Analytic.R.RamifiedPrimesFiniteness
import P.Analytic.H.HeckeLSeriesEulerLogarithm

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def coprimeLogCoeff {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.twistedMangoldt n / (Real.log n : ℂ) else 0

private lemma norm_div_log_le (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have hLogTwoLeLogN : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le hLogTwoLeLogN),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 hLogTwoLeLogN

private lemma lseriesSummable_of_norm_le_mul {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma lseriesSummable_coprimeLogCoeff {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coprimeLogCoeff c T) s := by
  refine lseriesSummable_of_norm_le_mul (c.twistedMangoldt_summable hs) (Real.log 2)⁻¹ fun n => ?_
  unfold coprimeLogCoeff
  split_ifs
  · exact norm_div_log_le _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma exists_prime_factor_mem_of_maximal {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have hAbsNormPNeZero : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self hAbsNormPNeZero, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, hFactorMem⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at hFactorMem
  exact hprime.mem_of_pow_mem _ hFactorMem

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem dividesDedekindZeta_of_lift (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : dividesDedekindZeta c' M) : dividesDedekindZeta c M := by
  classical
  choose d hTwistModEq hd using fun χ : Gal(K'/K) →* ℂˣ => exists_product_character c (Chebotarev.realizingHeckeCharacter hr χ)
  obtain ⟨R, hR⟩ := RayNormReciprocity.NormIndex.exists_finset_ramified_primes (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have hMemTPrime : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → RayNormReciprocity.isRamifiedPrime K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp hPRamified
    obtain ⟨ℓ, hℓ, hmem⟩ := exists_prime_factor_mem_of_maximal p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, hPRamified⟩, hℓ⟩, hmem⟩
  obtain ⟨A', hAPrimeDiff, hAPrimeNeZero, hAPrimeExpEq⟩ := exists_entire_factor_removing_primes c' T hMemTPrime
  choose A hADiff hANe hAExpEq using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_factor_removing_primes (d χ) T hMemTPrime
  obtain ⟨f', -, hfPrimeEq⟩ := exists_entire_pole_removed_lSeries hhk c'
  choose F hFEntire hFEq using fun χ : Gal(K'/K) →* ℂˣ => exists_entire_pole_removed_lSeries hhk (d χ)
  obtain ⟨f, E, g, -, hEDiff, hgd, hfe, hENeZero, hfg⟩ := h
  have hsum : coprimeLogCoeff c' T = ∑ χ ∈ Chebotarev.galoisCharacters K K', coprimeLogCoeff (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold coprimeLogCoeff
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, mangoldt_lift_eq_sum_twists hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := card_principal_twists_eq hr hhk hab c c' hc' d hd
  have hProductIdentity : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ Chebotarev.galoisCharacters K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ Chebotarev.galoisCharacters K K', A χ s * F χ s =
        (if (d χ).isPrincipal2 then s - 1 else 1) * exp (LSeries (coprimeLogCoeff (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).lSeries s = exp (LSeries (coprimeLogCoeff (d χ) T) s) := hAExpEq χ s hs
      rw [hFEq χ s hs, ← e]
      ring
    have e' : A' s * c'.lSeries s = exp (LSeries (coprimeLogCoeff c' T) s) := hAPrimeExpEq s hs
    have hL : ∑ χ ∈ Chebotarev.galoisCharacters K K', LSeries (coprimeLogCoeff (d χ) T) s =
        LSeries (coprimeLogCoeff c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => lseriesSummable_coprimeLogCoeff (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      hfPrimeEq s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have hOneMemChars : (1 : Gal(K'/K) →* ℂˣ) ∈ Chebotarev.galoisCharacters K K' := by simp [Chebotarev.galoisCharacters]
  have hEqTrivTwist : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have hTrivRealAtP := Chebotarev.realizing_trivial_toFun_eq_one (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (Chebotarev.realizingHeckeCharacter hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from hTrivRealAtP, mul_one]
  refine dividesDedekindZeta_of_eq_away_from hhk ⊤ top_ne_bot hEqTrivTwist ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) * (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s) * g s,
    hFEntire 1, hAPrimeDiff.mul hEDiff, ?_, hFEq 1, fun s hs => mul_ne_zero (hAPrimeNeZero s hs) (hENeZero s hs), ?_⟩
  · have hProdADifferentiable : Differentiable ℂ (∏ χ ∈ Chebotarev.galoisCharacters K K', A χ) :=
      Differentiable.finsetProd fun χ _ => hADiff χ
    have hProdEraseFDifferentiable : Differentiable ℂ (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => hFEntire χ
    rw [Finset.prod_fn] at hProdADifferentiable hProdEraseFDifferentiable
    exact (hProdADifferentiable.mul hProdEraseFDifferentiable).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [hfPrimeEq s hs, hfe s hs]
    have hProductIdentityAtS := hProductIdentity s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) hOneMemChars, hff] at hProductIdentityAtS
    calc F 1 s * ((∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) *
          (∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ Chebotarev.galoisCharacters K K', A χ s) *
          (F 1 s * ∏ χ ∈ (Chebotarev.galoisCharacters K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [hProductIdentityAtS]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end Deduction2.ZetaDivisibility
