/- Reading edition
P.M30759 · How do we obtain a homomorphism Kˣ → ℤ whose kernel lies in the p-units?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction), let K
be a number field and let p : Ideal (𝓞 K) be maximal (hp). The sole theorem
exists_valuation_hom_ker_le_units (w836323, source lines 15–32) constructs a homomorphism
g : Kˣ →* Multiplicative ℤ whose kernel satisfies g.ker ≤ localCongruenceSubgroup K p 0
(P.M51919, line 20). Although the underlying map from P.M73507 is surjective and has kernel equal
to localCongruenceSubgroup K p 0, this wrapper exposes only the one-sided inclusion needed by
P.M15558 and P.M28751.

1. Specialize the equivariant valuation map to K / K (source lines 17–18). Apply P.M73507's
   exists_equivariant_valuation_map (w585352, line 146) with M := K, σ := 1 : Gal(K/K), and
   π := Equiv.refl _. This gives a homomorphism
   φ : Kˣ →* Multiplicative ({Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) together
   with the equivalence hPhiKerIff: φ x = 1 ↔ ∀ Q, x ∈ localCongruenceSubgroup K Q.1 0.
2. Collapse the fiber over p to a singleton (source lines 19–24). Because the extension is K / K,
   Q.under (𝓞 K) = p simplifies to Q.1 = p, so maximalIdealOverP := ⟨p, hp, _⟩ is the unique
   element of the index subtype.
3. Project to the p-coordinate (source line 25). Define
   g := (Pi.evalMonoidHom (fun _ => Multiplicative ℤ) maximalIdealOverP).comp φ.
4. Check kernel inclusion (source lines 26–32). Given x ∈ g.ker, every Q in the fiber equals
   maximalIdealOverP, so funext gives φ x = 1, and hPhiKerIff evaluated at maximalIdealOverP
   yields x ∈ localCongruenceSubgroup K p 0.

Sanity check: for K = ℚ and p = (3), the sole maximal ideal of ℤ over (3) in ℚ / ℚ is (3) itself,
and g is Multiplicative.ofAdd ∘ v_3. Thus g(6) = ofAdd 1 ≠ 1 (6 is not a 3-unit), while
g(5/2) = ofAdd 0 = 1 and indeed 5, 2 ∉ (3) puts 5/2 ∈ localCongruenceSubgroup ℚ (3) 0.

Used by 1 internal module (P.M15558) and 0 direct external modules.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.E.EquivariantPrimeValuationMap

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_valuation_hom_ker_le_units (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 := by
  obtain ⟨φ, -, hPhiKerIff, -⟩ := RayNormReciprocity.NormIndex.CyclicFiltration.PrimesAbove.exists_equivariant_valuation_map (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let maximalIdealOverP : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) maximalIdealOverP).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = maximalIdealOverP := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (hPhiKerIff x).1 h1 maximalIdealOverP

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
