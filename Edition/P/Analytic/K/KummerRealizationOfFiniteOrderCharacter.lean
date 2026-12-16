/- Reading edition
P.M63840 · Can every exponent-n Hecke character over a field with ζ_n be realized by a Galois one?

In namespace Deduction2.ZetaDivisibility (v648205.w538264, project-zeros), the sole theorem
exists_kummer_realization (w382647, source lines 13–22) takes a number field K : Type, n : ℕ with
hn : 3 ≤ n, ζ : K with hζ : IsPrimitiveRoot ζ n, and c : HeckeCharacter K (w043154, from
P.M33870) satisfying hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1.
It yields an abelian Galois extension L / K (L : Type), a character ψ : Gal(L/K) →* ℂˣ, and an
ideal a : Ideal (𝓞 K) with a ≠ ⊥ such that every maximal ideal p with ¬ a ≤ p satisfies
¬ RayNormReciprocity.isRamifiedPrime (w988379, from P.M96595) K L p and
c.toFun p = ψ (RayNormReciprocity.arithmeticFrobeniusOrOne (v254319, from P.M96595) K L p).

1. Specialize avoidance to the empty set (source lines 20–21). Invoke
   Deduction2.ZetaDivisibility.CoverStatement.exists_kummer_realization_avoiding (w460569, from
   P.M16968) with ideals := ∅, discharging the vacuous side condition by simp.
2. Repack the witness (source lines 20, 22). Unpack L, its four typeclass instances (fieldLInst
   w674330, numberFieldLInst w399631, algebraKLInst w514551, galoisKLInst w532452), hab, ψ, a,
   and ha, discard the vacuous avoidance clause with -, and return the remaining tuple.

The condition 3 ≤ n is inherited from P.M16968 so K is totally complex; callers starting from any
n₀ ≥ 1 (such as P.M58811) replace n₀ with n₀ * 3 and pass to an extension containing ζ_{3 n₀}.
The exponent condition hc is asked only on nonzero ideals coprime to c.modulus.

Small case. For K = ℚ(ζ₃), n = 3, and the trivial character c (modulus ⊤, c.toFun I = 1 on all
nonzero ideals), L = ℚ(ζ₃), ψ = 1, and a = ⊤ satisfy the conclusion (P.M16968 supplies an abelian
Kummer extension and nonzero a meeting the same contract).

Imported directly only by P.M58811 (P.Analytic.E.EveryHeckeCharacterDividesSomeZeta), and
transitively by P.M84294, P.M53381, P.M78248, and P.M58431 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.K.KummerRealizationAvoidingPrimes

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_kummer_realization {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : HeckeCharacter K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ RayNormReciprocity.isRamifiedPrime K L p ∧ c.toFun p = ψ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) := by
  obtain ⟨L, fieldLInst, numberFieldLInst, algebraKLInst, galoisKLInst, hab, ψ, a, ha, -, h⟩ :=
    Deduction2.ZetaDivisibility.CoverStatement.exists_kummer_realization_avoiding hn hζ c hc ∅ (by simp)
  exact ⟨L, fieldLInst, numberFieldLInst, algebraKLInst, galoisKLInst, hab, ψ, a, ha, h⟩

end

end Deduction2.ZetaDivisibility
