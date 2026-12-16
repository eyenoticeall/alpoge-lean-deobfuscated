/- Reading edition
P.M00739 · How does [Kˣ : (Kˣ)ⁿ · U_{S,k}] compare to the product of local indices over S?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
let K : Type be a number field (source line 16). The sole theorem
index_global_congruence_le_prod_local (w516075, source lines 18–62) takes n, k : ℕ and a finset
S : Finset (Ideal (𝓞 K)) of maximal ideals (hS), and proves
  (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≤
    ∏ p ∈ S, (nthPowerSubgroup K n ⊔ localCongruenceSubgroup K p k).index,
with nthPowerSubgroup (w223195) and localCongruenceInter (w728110) from P.M63431 and
RayNormReciprocity.NormIndex.localCongruenceSubgroup (w186004) from P.M51919.

1. Intersection contained in join (source lines 23–55). Given x lying in
   nthPowerSubgroup K n ⊔ localCongruenceSubgroup K p k for every p ∈ S, use classical choice to
   pick w : Ideal (𝓞 K) → Kˣ with x * (w p ^ n)⁻¹ ∈ localCongruenceSubgroup K p k for all p ∈ S
   (and w p = 1 for p ∉ S, lines 28–41). Apply weak approximation
   exists_approximation_with_prescribed_signs (w435568, from P.M21923, line 42) at level k with
   trivial signs fun _ => 1 to get b : Kˣ with b * (w p)⁻¹ ∈ localCongruenceSubgroup K p k for
   all p ∈ S. Raising to the n-th power shows x * (b ^ n)⁻¹ ∈ localCongruenceInter K S k
   (lines 43–51), so x = b ^ n * (x * (b ^ n)⁻¹) lies in the join (lines 52–55).
2. Reverse inclusion and equality (source lines 56–58). hSupLeInf (w112245, lines 56–57) records
   the easy inclusion via le_iInf₂ and sup_le_sup_left, and le_antisymm equates the two
   subgroups (line 58).
3. Product of indices (source lines 59–62). Apply .le to index_iInf_eq_prod (w046104, from
   P.M62237, line 59), discharging simultaneous approximation via a second call to
   exists_approximation_with_prescribed_signs (line 61) and Subgroup.mem_sup_right (line 62).

The proof actually establishes equality of indices (via index_iInf_eq_prod) before projecting to
≤. Neither n > 0 nor k > 0 is required: for n = 0, nthPowerSubgroup K 0 = ⊥; for k = 0,
localCongruenceSubgroup K p 0 is the subgroup of p-adic units in Kˣ.

Small case. For S = ∅, localCongruenceInter K ∅ k = ⊤, giving ⊤.index = 1 ≤ 1 = ∏ p ∈ ∅, _.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.W.WeakApproximationWithSigns
import P.Analytic.I.IndexOfIntersectionUnderApproximation

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem index_global_congruence_le_prod_local (n : ℕ) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : ℕ) :
    (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≤
      ∏ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index := by
  classical
  have hle : (⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k)) ≤ nthPowerSubgroup K n ⊔ localCongruenceInter K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, x ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      intro p hp
      exact (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx) p)) hp
    have hw : ∀ p : Ideal (𝓞 K), ∃ w : Kˣ,
        p ∈ S → x * (w ^ n)⁻¹ ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
      intro p
      by_cases hp : p ∈ S
      · obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp (hx' p hp)
        obtain ⟨w, rfl⟩ := hy
        refine ⟨w, fun _ => ?_⟩
        rw [← hyz]
        have e : (powMonoidHom n : Kˣ →* Kˣ) w * z * (w ^ n)⁻¹ = z := by
          rw [powMonoidHom_apply, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [e]
        exact hz
      · exact ⟨1, fun h => absurd h hp⟩
    choose w hw using hw
    obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) w (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ localCongruenceInter K S k := by
      refine Subgroup.mem_iInf.mpr fun p => Subgroup.mem_iInf.mpr fun hp => ?_
      have h1 := hw p hp
      have h2 : (b * (w p)⁻¹) ^ n ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := Subgroup.pow_mem _ (hb p hp) n
      have e : x * (b ^ n)⁻¹ = (x * (w p ^ n)⁻¹) * ((b * (w p)⁻¹) ^ n)⁻¹ := by
        rw [mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc, mul_left_comm ((w p ^ n)⁻¹),
          inv_mul_cancel, mul_one]
      rw [e]
      exact mul_mem h1 (inv_mem h2)
    have e : x = b ^ n * (x * (b ^ n)⁻¹) := by
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [e]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hc
  have hSupLeInf : nthPowerSubgroup K n ⊔ localCongruenceInter K S k ≤ ⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k) :=
    le_iInf₂ fun p hp => sup_le_sup_left (iInf₂_le p hp) _
  rw [le_antisymm hSupLeInf hle]
  refine (RayNormReciprocity.NormIndex.index_iInf_eq_prod S _ ?_).le
  intro g
  obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) g (fun _ => 1)
  exact ⟨b, fun p hp => Subgroup.mem_sup_right (hb p hp)⟩

end

end Deduction2.ZetaDivisibility.CoverStatement
