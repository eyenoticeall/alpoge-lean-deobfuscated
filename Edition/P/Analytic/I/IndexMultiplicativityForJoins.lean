/- Reading edition
P.M68893 · How does the index of H factor through the join H ⊔ U in a commutative group?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
the sole theorem index_sup_mul_index_subgroupOf (w447027, source lines 14–19) shows that for any
commutative group G : Type* and any subgroups H, U : Subgroup G,
  (H ⊔ U).index * (H.subgroupOf U).index = H.index.

1. Apply Subgroup.relIndex_mul_index to le_sup_left : H ≤ H ⊔ U, obtaining
   H.relIndex (H ⊔ U) * (H ⊔ U).index = H.index (source line 16).
2. Rewrite H.relIndex (H ⊔ U) via Subgroup.relIndex_sup_left (source line 17) to H.relIndex U,
   which is definitionally (H.subgroupOf U).index (using commutativity of G).
3. Swap the two factors with mul_comm (source lines 18–19).

No finiteness hypothesis on G, H, or U is needed. In Mathlib, Subgroup.index returns 0 for an
infinite quotient, and 0 * m = m * 0 = 0 in ℕ agrees with [G : H] being infinite iff [G : H ⊔ U]
or [U : H ∩ U] is infinite.

Small cases. For U = ⊥, H.index * 1 = H.index; for U = ⊤, 1 * H.index = H.index. In
Multiplicative (ZMod 12) with H = ⟨ofAdd 6⟩ (index 6) and U = ⟨ofAdd 4⟩ (size 3), H ⊔ U =
⟨ofAdd 2⟩ has index 2 and H.subgroupOf U = ⊥ has index 3, giving 2 * 3 = 6.

Imported directly only by P.M16968 (outside all 56 entry trees).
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

theorem index_sup_mul_index_subgroupOf {G : Type*} [CommGroup G] (H U : Subgroup G) :
    (H ⊔ U).index * (H.subgroupOf U).index = H.index := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ U)
  rw [Subgroup.relIndex_sup_left] at h
  rw [mul_comm]
  exact h

end

end Deduction2.ZetaDivisibility.CoverStatement
