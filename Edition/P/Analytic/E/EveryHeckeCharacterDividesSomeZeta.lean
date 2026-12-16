/- Reading edition
P.M58811 · Does every Hecke character L-function divide some Dedekind zeta function?

For any number field K and HeckeCharacter K named c (w043154, P.M33870), the theorem
exists_field_dividesDedekindZeta (w689543, source lines 22–60, in namespace
Deduction2.ZetaDivisibility = v648205.w538264) produces a number field M satisfying
dividesDedekindZeta c M (w305961, P.M60344). The two analytic/Galois inputs
galoisCharacterRealization (w590000) and heckeAnalyticContinuation (w632576) are supplied by the
upstream theorems Deduction2.exists_character_of_extension (w302545, P.M38374) and
Deduction2.character_result (w931557, P.M54508), not taken as arguments of this theorem.

1. Exponent and cyclotomic lift (lines 25–27). By exists_pow_eq_one_on_coprime (v553956, P.M78780),
   c has finite exponent n₀ > 0 on nonzero ideals coprime to c.modulus. Multiplying by 3 ensures
   hn : 3 ≤ n₀ * 3 even when n₀ is 1 or 2. Applying P.M24001 (w845481) yields an abelian Galois
   totally complex extension K'/K containing a primitive (n₀ * 3)-th root of unity ζ.
2. Pullback and exponent check (lines 28–38). Applying P.M87949 (w323089) gives c' on K' with
   c'.toFun I = c.toFun (relNorm (𝓞 K) I). For nonzero I coprime to c'.modulus, c'.toFun I ≠ 0
   by c'.eq_zero_iff, so relNorm I is nonzero (Ideal.relNorm_eq_bot_iff) and coprime to c.modulus
   (by contradiction with c.eq_zero_iff); hence c'.toFun I ^ (n₀ * 3) = (c.toFun (relNorm I) ^ n₀)³
   = 1.
3. Kummer realization (lines 39–41). Applying exists_kummer_realization (w382647, P.M63840) to c'
   gives an abelian Galois extension L/K', a homomorphism ψ : Gal(L/K') →* ℂˣ, and a nonzero ideal
   a of 𝓞 K' away from which every maximal ideal p is unramified in L/K' and satisfies
   c'.toFun p = ψ (arithmeticFrobeniusOrOne K' L p) (v254319). Bind hr and hhk (lines 40–41).
4. Agreement with the realizing Hecke character (lines 42–57). For maximal p with ¬ a ≤ p, unpack
   hpUnram : ¬ isRamifiedPrime K' L p (w092302) and hVal (w107972). Pick a maximal ideal Q of 𝓞 L
   lying over p (Ideal.exists_maximal_ideal_liesOver_of_isIntegral, lines 46–47). By P.M46765,
   inertia_eq_bot_of_unramified (w715210) gives hInertiaBot : Q.inertia Gal(L/K') = ⊥ (w660186,
   line 48), and isArithFrob_frobenius (w015166) gives IsArithFrobAt for arithmeticFrobeniusOrOne
   (line 49). Evaluating (hr K' L ψ).choose_spec.1 (which specifies
   Chebotarev.realizingHeckeCharacter hr ψ, w636409.w043416) at Q and resolving the trivial-inertia
   branch via hInertiaBot proves hcPrimeEqRealizing (w763468): c'.toFun p equals the realizing
   character at p.
5. Divisibility and descent (lines 58–60). realization_dividesDedekindZeta (w414495, P.M18136) and
   dividesDedekindZeta_of_eq_away_from (w759860, P.M91847) give hcPrimeDivZeta :
   dividesDedekindZeta c' L (w157548). Finally dividesDedekindZeta_of_lift (w506445, P.M13969)
   descends divisibility along the abelian extension K'/K to dividesDedekindZeta c L.

Boundaries, unused items, and local renames.
- The returned field M = L is Galois over K', not necessarily over K, and the conclusion does not
  expose [Algebra K M] (dividesDedekindZeta requires no algebra map).
- hcMod (w245098, line 28) is bound and unused because lines 31–37 test coprimality via eq_zero_iff.
  Import P.M20871 (line 3) is unused in the body.
- Renamed locals in this file: w092302 hRam → hpUnram (it asserts ¬ isRamifiedPrime), w660186
  hFrob → hInertiaBot (it asserts Q.inertia Gal(L/K') = ⊥, not Frobenius), w763468 hMaxIdeals →
  hcPrimeEqRealizing, and w157548 hCond → hcPrimeDivZeta.

Small case. Even when c is trivial on K = ℚ with n₀ = 1, line 26 sets n = 3 so K' = ℚ(ζ₃) (not ℚ)
satisfies 3 ≤ n for P.M24001 and P.M63840, and M is the resulting abelian extension L of ℚ(ζ₃).

Downstream. P.M84294 (InternalERHImpliesHeckeGRH) is the sole direct importer (transitively
reaching P.M53381, P.M78248, and P.M58431).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta
import P.Analytic.H.HeckeCharactersHaveFiniteOrder
import P.Analytic.A.AbelianTotallyComplexCyclotomicExtension
import P.Analytic.B.BaseChangeToTotallyComplexField
import P.Analytic.K.KummerRealizationOfFiniteOrderCharacter
import P.Analytic.R.RealizedGaloisCharacterDividesZeta
import P.Analytic.Z.ZetaDivisibilityAwayFromFiniteSet
import P.Analytic.D.DescentOfZetaDivisibilityFromAbelianLift
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.G.GaloisCharacterRealization
import P.Analytic.H.HeckeContinuationAndGrowthAssembly

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_field_dividesDedekindZeta {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), dividesDedekindZeta c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := exists_pow_eq_one_on_coprime c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := exists_abelian_totally_complex_root_of_unity K hn
  obtain ⟨c', hcMod, hc'⟩ := exists_hecke_character_comp_rel_norm hK' c
  have hCharPowOne : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have hcNeZero : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have hRelNormNeBot : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have hRelNormCoprime : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply hcNeZero
      rw [hc' I]
      exact (c.eq_zero_iff _ hRelNormNeBot).mpr hnc
    rw [hc' I, pow_mul, hc _ hRelNormNeBot hRelNormCoprime, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := exists_kummer_realization hn hζ c' hCharPowOne
  have hr : galoisCharacterRealization := Deduction2.exists_character_of_extension
  have hhk : heckeAnalyticContinuation := Deduction2.character_result
  have hcPrimeEqRealizing : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (Chebotarev.realizingHeckeCharacter hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨hpUnram, hVal⟩ := hψ p hp hap
    obtain ⟨Q, hQMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := hQLiesOver.over.symm
    have hInertiaBot := RayNormReciprocity.inertia_eq_bot_of_unramified hpUnram Q hQ
    have hσ := RayNormReciprocity.isArithFrob_frobenius hab hp hpUnram Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (RayNormReciprocity.arithmeticFrobeniusOrOne K' L p) hσ
    have hInertiaTrivial : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [hInertiaBot, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos hInertiaTrivial, hQ] at hd
    rw [hVal]
    exact hd.symm
  have hcPrimeDivZeta : dividesDedekindZeta c' L :=
    dividesDedekindZeta_of_eq_away_from hhk a ha hcPrimeEqRealizing (realization_dividesDedekindZeta hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, dividesDedekindZeta_of_lift hr hhk hab' c c' hc' hcPrimeDivZeta⟩

end

end Deduction2.ZetaDivisibility
