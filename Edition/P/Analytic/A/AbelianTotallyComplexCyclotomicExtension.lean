/- Reading edition
P.M24001 · Can every number field be enlarged to an abelian totally complex cyclotomic field?

Given a number field K and an integer n with 3 ≤ n, the main theorem
exists_abelian_totally_complex_root_of_unity (w845481, source lines 11–24, in namespace
Deduction2.ZetaDivisibility = v648205.w538264) produces a number field extension K'/K that is
Galois with abelian Galois group, has only complex infinite places, and contains a primitive n-th
root of unity ζ.

1. Witness (lines 15–18). Set K' = CyclotomicField n K. From 3 ≤ n the proof supplies NeZero n,
   takes the canonical primitive n-th root of unity hζ from IsCyclotomicExtension.zeta_spec, and
   gets IsGalois K K' from IsCyclotomicExtension.isGalois.
2. Abelian Galois group (lines 19–21). Injectivity of hζ.autToPow_injective K reduces
   a * b = b * a in Gal(K'/K) to multiplicativity (map_mul) and commutativity (mul_comm).
3. Totally complex (lines 22–24). Using 2 < n from 3 ≤ n, hζ.nrRealPlaces_eq_zero_of_two_lt gives
   nrRealPlaces K' = 0, so nrRealPlaces_eq_zero_iff.mp gives IsTotallyComplex K' and hence
   w.IsComplex for every infinite place w of K'.

Boundaries and unused items.
- The bound 3 ≤ n is needed uniformly: n = 0 fails NeZero n, while n = 1 and n = 2 leave K = ℚ
  with a real place. The theorem does not claim K' is minimal or bound [K' : K].
- Imports P.M33870 (line 2) and P.M20871 (line 3) are unused in the body; only Mathlib is used.

Small case. For K = ℚ and n = 3, K' = CyclotomicField 3 ℚ has abelian Galois group of degree 2
over ℚ, contains a primitive cube root of unity, and satisfies nrRealPlaces K' = 0.

Downstream. P.M58811 (EveryHeckeCharacterDividesSomeZeta) is the sole direct importer, calling the
theorem with n = n₀ * 3 (transitively reaching P.M84294, P.M53381, P.M78248, and P.M58431).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_abelian_totally_complex_root_of_unity (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (_ : IsGalois K K'),
      (∀ a b : Gal(K'/K), a * b = b * a) ∧ (∀ w : InfinitePlace K', w.IsComplex) ∧
      ∃ ζ : K', IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec n K (CyclotomicField n K)
  refine ⟨CyclotomicField n K, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {n} K (CyclotomicField n K), ?_, ?_, ⟨_, hζ⟩⟩
  · intro a b
    apply hζ.autToPow_injective K
    rw [map_mul, map_mul, mul_comm]
  · have h0 : nrRealPlaces (CyclotomicField n K) = 0 := hζ.nrRealPlaces_eq_zero_of_two_lt (by omega)
    have hT : IsTotallyComplex (CyclotomicField n K) := nrRealPlaces_eq_zero_iff.mp h0
    exact hT.isComplex

end

end Deduction2.ZetaDivisibility
