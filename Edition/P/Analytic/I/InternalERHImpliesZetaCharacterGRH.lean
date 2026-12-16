/- Reading edition
P.M53381 · How does the Deduction2 ERH-to-GRH implication transfer to ZetaTheory?

The theorem heckeGRH_of_internalERH (w144680, source lines 8–9, in namespace
Deduction2.Compatibility = v648205.v879065) takes h : ZetaTheory.internalERH (w920300.w740790,
P.M62342) and returns ZetaTheory.heckeGRH (w920300.w753708, P.M34183). It is conditional on h and
does not prove ZetaTheory.internalERH.

1. Bridge call (line 9). Given a number field K and c : ZetaTheory.HeckeCharacter K, return
   Deduction2.internalERH_implies_heckeGRH h K (fromZetaCharacter c), combining P.M84294 (w266484)
   and fromZetaCharacter (w828087, P.M73338). No rewrite is needed because every component matches
   definitionally:
   - ZetaTheory.internalERH (P.M62342) and Deduction2.internalERH (P.M33870) have identical
     definitions.
   - fromZetaCharacter copies toFun, modulus, and supportSet2 verbatim, so isPrincipal2, coeff, and
     lSeries (P.M33870) reduce definitionally to isPrincipal2, coeff, and lFunction (P.M79029).
   - Deduction2.HeckeCharacter.satisfiesGRH (P.M20871) has the same body as
     ZetaTheory.HeckeCharacter.SatisfiesGeneralizedRiemannHypothesis (P.M34183), so the two
     heckeGRH propositions coincide after fromZetaCharacter.

Boundaries.
- All four imports (P.M73338, P.M84294, P.M62342, P.M34183) are used; Mathlib is not imported
  directly. No local identifiers are renamed in this file.

Small case. For c : ZetaTheory.HeckeCharacter ℚ trivial of modulus ⊤, fromZetaCharacter c is the
same constant-1 data as a Deduction2.HeckeCharacter ℚ, so the witness entire function f from
P.M84294 directly satisfies ZetaTheory.HeckeCharacter.SatisfiesGeneralizedRiemannHypothesis c.

Downstream. P.M78248 (P.Zeta.H.HeckeGRHFromInternalERH, heckeGRH_holds) is the sole direct
importer, applying this theorem to Consequences.erhProof; P.M58431
(P.Analytic.F.FiveModuleImportCollection) is the only further transitive importer, bundling
P.M78248 with four other imports and adding no new declarations.
-/

import P.Analytic.Z.ZetaCharacterCompatibility
import P.Analytic.I.InternalERHImpliesHeckeGRH
import P.Zeta.A.ArtinRiemannHypothesisStatements
import P.Zeta.H.HeckeGRHAndEulerFactors

namespace Deduction2.Compatibility

theorem heckeGRH_of_internalERH (h : ZetaTheory.internalERH) : ZetaTheory.heckeGRH :=
  fun K _ _ c => Deduction2.internalERH_implies_heckeGRH h K (fromZetaCharacter c)

end Deduction2.Compatibility
