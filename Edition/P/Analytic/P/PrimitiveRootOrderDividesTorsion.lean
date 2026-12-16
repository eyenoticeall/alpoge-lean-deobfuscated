/- Reading edition
P.M17010 (project-zeros) · Why does the order of a primitive root of unity divide Units.torsionOrder K?

For a number field K, a natural number n with hn : 0 < n, and ζ : K with hζ : IsPrimitiveRoot ζ n,
dvd_torsionOrder_of_primitiveRoot (w509666, source lines 16–19) proves n ∣ Units.torsionOrder K.

1. Convert hn : 0 < n into a local instance NeZero n via ⟨hn.ne'⟩ (line 18).
2. Delegate directly to NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ (line 19).

Boundary cases: n = 1 works with ζ = 1 (1 ∣ Units.torsionOrder K for every K). The positivity
hypothesis hn cannot be dropped: for n = 0, the element 2 : ℚ satisfies 2 ^ 0 = 1 and
2 ^ l = 1 → l = 0 (so IsPrimitiveRoot (2 : ℚ) 0 holds), whereas Units.torsionOrder ℚ = 2 and 0 ∤ 2.

Small-case check: for K = ℚ, Units.torsion ℚ = {±1} has order 2, and ζ = -1 gives 2 ∣ 2. For
K = ℚ(ζ₃), Units.torsion K = μ₆ has order 6, and ζ = ζ₃ gives 3 ∣ 6.

Used directly only by P.M26586 (line 117) to supply the divisibility hypothesis of P.M30302.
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

theorem dvd_torsionOrder_of_primitiveRoot {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ Units.torsionOrder K := by
  have : NeZero n := ⟨hn.ne'⟩
  exact NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ

end

end Deduction2.ZetaDivisibility.CoverStatement
