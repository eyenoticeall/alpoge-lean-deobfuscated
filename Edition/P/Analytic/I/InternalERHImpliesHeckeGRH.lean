/- Reading edition
P.M84294 · How does internal ERH imply GRH for every Deduction2 Hecke character?

The theorem internalERH_implies_heckeGRH (w266484, source lines 9–12, in namespace Deduction2 =
v648205) proves the conditional implication internalERH → heckeGRH (w740790 in P.M33870; w753708 in
P.M20871). It does not prove internalERH itself.

1. Introduce hERH : internalERH (w673464), a number field K, and c : HeckeCharacter K (line 10).
2. Apply Deduction2.ZetaDivisibility.exists_field_dividesDedekindZeta (w689543, P.M58811) to obtain
   a number field M with h : dividesDedekindZeta c M (line 11).
3. Apply Deduction2.ZetaDivisibility.satisfiesGRH_of_dividesDedekindZeta (w622888, P.M77630) to
   hERH and h to obtain c.satisfiesGRH (line 12).

Boundaries and local renames.
- The statement of step 2 exposes only a number field M satisfying dividesDedekindZeta c M, without
  an [Algebra K M] instance (internally P.M58811 constructs M as an abelian tower L/K'/K).
- Renamed local in this file: w673464 baseType → hERH (it is the hypothesis internalERH, matching
  the binder name in P.M77630).

Small case. Given K = ℚ and any character c (e.g. trivial of modulus ⊤), step 2 picks M and step 3
transfers the zero-line property of (s - 1) * dedekindZeta M s from hERH M to c's regularized
L-series.

Downstream. P.M53381 (InternalERHImpliesZetaCharacterGRH) is the sole direct importer (transitively
reaching P.M78248 and P.M58431).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.E.EveryHeckeCharacterDividesSomeZeta
import P.Analytic.G.GRHFromZetaDivisibility

namespace Deduction2

theorem internalERH_implies_heckeGRH : internalERH → heckeGRH := by
  intro hERH K _ _ c
  obtain ⟨M, _, _, h⟩ := Deduction2.ZetaDivisibility.exists_field_dividesDedekindZeta c
  exact Deduction2.ZetaDivisibility.satisfiesGRH_of_dividesDedekindZeta hERH h

end Deduction2
