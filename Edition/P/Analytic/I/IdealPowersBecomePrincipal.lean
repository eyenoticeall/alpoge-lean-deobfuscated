/- Reading edition
P.M02017 (project-zeros) · Is there one positive exponent making every nonzero ideal principal?

For any number field K, exists_pow_ideal_principal (w337194, source lines 16–28) produces a single
m : ℕ with 0 < m such that every ideal p : Ideal (𝓞 K) with p ≠ ⊥ satisfies Ideal.span {x} = p ^ m
for some x : 𝓞 K.

1. Set m = Fintype.card (ClassGroup (𝓞 K)); Fintype.card_pos gives 0 < m (line 19). Because m is
   chosen before quantifying over p, it depends only on K.
2. Given p ≠ ⊥, view p and p ^ m as elements of nonZeroDivisors (Ideal (𝓞 K)) (lines 20–21). In the
   finite group ClassGroup (𝓞 K), map_pow and pow_card_eq_one give ClassGroup.mk0 (p ^ m) = 1
   (lines 22–26).
3. ClassGroup.mk0_eq_one_iff converts triviality in the class group to Submodule.IsPrincipal, and
   Submodule.IsPrincipal.generator supplies x with Ideal.span {x} = p ^ m (lines 27–28).

Boundary cases: p = ⊤ is allowed (x = 1 gives Ideal.span {1} = ⊤ = ⊤ ^ m). The hypothesis p ≠ ⊥
excludes only the zero ideal so that ClassGroup.mk0 applies (though x = 0 also satisfies
Ideal.span {0} = ⊥ ^ m whenever 0 < m). The exponent m is the full class number, not necessarily the
minimal exponent of ClassGroup (𝓞 K).

Small-case check: for K = ℚ, 𝓞 K ≃ ℤ has class number m = 1, and every nonzero ideal (d) satisfies
Ideal.span {d} = (d) ^ 1. For K = ℚ(√-5), the class number is m = 2, and the non-principal ideal
p = (2, 1 + √-5) satisfies p ^ 2 = (4, 2 + 2√-5, -4 + 2√-5) = Ideal.span {2}, since
(2 + 2√-5) - (-4 + 2√-5) - 4 = 2.

Used directly only by P.M26586 (line 43) to kill each prime in S inside the S-unit valuation map.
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

theorem exists_pow_ideal_principal :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Ideal (𝓞 K), p ≠ ⊥ → ∃ x : 𝓞 K, Ideal.span {x} = p ^ m := by
  classical
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, fun p hp => ?_⟩
  have hp0 : p ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hp
  have hPowMem : p ^ Fintype.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hp0 _
  have h1 : ClassGroup.mk0 ⟨p ^ Fintype.card (ClassGroup (𝓞 K)), hPowMem⟩ = 1 := by
    have e : (⟨p ^ Fintype.card (ClassGroup (𝓞 K)), hPowMem⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
        (⟨p, hp0⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) := rfl
    rw [e, map_pow]
    exact pow_card_eq_one
  have hPrincipal := (ClassGroup.mk0_eq_one_iff hPowMem).mp h1
  exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩

end

end Deduction2.ZetaDivisibility.CoverStatement
