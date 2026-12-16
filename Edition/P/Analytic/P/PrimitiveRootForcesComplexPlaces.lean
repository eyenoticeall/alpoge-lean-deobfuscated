/- Reading edition
P.M55820 · Why is a number field containing a primitive n-th root of unity (n ≥ 3) totally complex?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement, v648205.w538264.w107924,
source line 8), `isComplex_of_primitiveRoot_three_le` (w812139, source lines 16–28) takes a number
field `K : Type` (line 14), `n : ℕ` with `hn : 3 ≤ n`, `ζ : K` with `hζ : IsPrimitiveRoot ζ n`,
and any infinite place `v : InfinitePlace K`, and proves `v.IsComplex`.

1. Assume for contradiction `¬ v.IsComplex`, obtaining `hr : v.IsReal` via
   `not_isComplex_iff_isReal` (lines 18–19) and a real embedding `ψ : K →+* ℝ` via
   `embedding_of_isReal hr` (line 20).
2. Because `ψ` is injective (from the field `K` into `ℝ`), `ψ ζ` is still a primitive `n`-th root
   of unity in `ℝ` (line 21).
3. Taking absolute values in `(ψ ζ) ^ n = 1` gives `|ψ ζ| ^ n = 1` (line 23). Since `|ψ ζ| ≥ 0`
   and `n ≠ 0` (line 22), `|ψ ζ| = 1` (line 24), hence `(ψ ζ) ^ 2 = |ψ ζ| ^ 2 = 1` (line 25).
4. By `IsPrimitiveRoot.pow_eq_one_iff_dvd`, `n ∣ 2` (line 26), so `n ≤ 2` (line 27), contradicting
   `3 ≤ n` (line 28).

Small-case check and boundaries: `3 ≤ n` is sharp because `ℚ` has a real place and contains
primitive `1`-st (`ζ = 1`) and `2`-nd (`ζ = −1`) roots of unity. For `n = 3`, `K = ℚ(e^(2πi/3))`
has only complex infinite places (its roots of unity of order `3` have nonzero imaginary part in
every embedding into `ℂ`).

Imported by P.M70874 (LocalPowerSUnitsAreGlobalPowers) and P.M16968
(KummerRealizationAvoidingPrimes).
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

theorem isComplex_of_primitiveRoot_three_le {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (v : InfinitePlace K) : v.IsComplex := by
  by_contra h
  have hr : v.IsReal := not_isComplex_iff_isReal.mp h
  set ψ : K →+* ℝ := embedding_of_isReal hr with hψ
  have hp : IsPrimitiveRoot (ψ ζ) n := hζ.map_of_injective ψ.injective
  have hnNeZero : n ≠ 0 := by omega
  have h1 : |ψ ζ| ^ n = 1 := by rw [← abs_pow, hp.pow_eq_one, abs_one]
  have h2 : |ψ ζ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hnNeZero).mp h1
  have h3 : ψ ζ ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
  have h4 : n ∣ 2 := (hp.pow_eq_one_iff_dvd 2).mp h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  omega

end

end Deduction2.ZetaDivisibility.CoverStatement
