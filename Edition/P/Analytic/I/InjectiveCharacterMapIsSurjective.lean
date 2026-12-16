/- Reading edition
P.M99723 · When is an injection between character groups of two finite abelian groups surjective?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
the sole theorem surjective_of_injective_of_card_le (v309861, source lines 15–23) takes finite
groups Q, G : Type* with [CommGroup Q], [Group G], an explicit commutativity proof
hab : ∀ a b : G, a * b = b * a (so both Q and G are finite abelian), an injective function
θ : (G →* ℂˣ) → (Q →* ℂˣ) (hθ), and hcard : Nat.card Q ≤ Nat.card G. It concludes
Function.Surjective θ.

1. Upgrade G locally to CommGroup G using hab (source line 18).
2. Obtain Finite (Q →* ℂˣ) via finite_complex_characters (w828331, from P.M62525, source
   line 19), and equate Nat.card (Q →* ℂˣ) = Nat.card Q and Nat.card (G →* ℂˣ) = Nat.card G via
   card_complex_characters (w210180, from P.M62525, lines 20–21). Both live in
   Deduction2.RayNormReciprocity.ResidueRing (v043024).
3. Deduce Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) from Nat.card_le_card_of_injective (source
   line 22), and combine with hcard in Function.Injective.bijective_of_nat_card_le (line 23) to
   get surjectivity (and hence bijectivity, forcing Nat.card Q = Nat.card G).

Note θ is only an arbitrary function, not assumed to be a group homomorphism. Both groups must
be abelian: if G = Equiv.Perm (Fin 3) (|G| = 6) and Q = Multiplicative (ZMod 2 × ZMod 2)
(|Q| = 4 ≤ 6), then |G →* ℂˣ| = 2 < 4 = |Q →* ℂˣ|, so an injection {1, sgn} ↪ (Q →* ℂˣ) fails to
be surjective.

Small cases. For trivial Q and G (Nat.card = 1), both character groups are singletons and θ is
surjective. For |Q| = |G| = 2, any injection between the two 2-element duals is surjective.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.F.FiniteMonoidCharacterOrthogonality

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surjective_of_injective_of_card_le {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := Deduction2.RayNormReciprocity.ResidueRing.finite_complex_characters
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := Deduction2.RayNormReciprocity.ResidueRing.card_complex_characters
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := Deduction2.RayNormReciprocity.ResidueRing.card_complex_characters
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end Deduction2.ZetaDivisibility.CoverStatement
