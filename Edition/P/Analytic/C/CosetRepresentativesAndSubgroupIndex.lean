/- Reading edition
P.M61213 · How does a finite relative index control subsets pairwise distinct modulo a subgroup?

In namespace Deduction2.ZetaDivisibility.CoverStatement (v648205.w538264.w107924, project-zeros),
let G : Type* be a commutative group (source line 9; universe-polymorphic, not assumed finite).
Neither theorem assumes P ≤ U; both work with P.subgroupOf U : Subgroup U and assume
hfin : (P.subgroupOf U).index ≠ 0 (since Subgroup.index equals 0 for infinite quotients in
Mathlib, this says U ⧸ P.subgroupOf U is finite).

1. Upper bound on coset-distinct finsets (card_le_index_of_distinct_cosets, w065281, source
   lines 11–25). Given F : Finset G with hFSubset2 : ∀ u ∈ F, u ∈ U (w963781) and
   hF : ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ P → u = v, proves F.card ≤ (P.subgroupOf U).index. Derives
   Finite (U ⧸ P.subgroupOf U) from hfin (line 15), maps F into U ⧸ P.subgroupOf U (line 16),
   checks injectivity using mul_comm to turn a⁻¹ * b ∈ P into b * a⁻¹ ∈ P (lines 17–22), and
   applies Nat.card_le_card_of_injective (lines 23–25).
2. Finite generating set attaining the index (exists_finset_closure_index_eq, w917540, source
   lines 27–56). Produces F : Finset G with ∀ u ∈ F, u ∈ U and
     Nat.card (Subgroup.closure (F : Set G) ⧸ P.subgroupOf (Subgroup.closure (F : Set G))) =
       (P.subgroupOf U).index.
   Endows U ⧸ P.subgroupOf U with Fintype (lines 32–33), defines F as the image of Quotient.out
   over all cosets (line 34), checks F ⊆ U (hFSubset2, w963781, lines 35–38) and
   Subgroup.closure (F : Set G) ≤ U (hV, line 40), builds φ : Subgroup.closure (F : Set G) →*
   U ⧸ P.subgroupOf U (lines 41–42), verifies surjectivity via QuotientGroup.out_eq'
   (lines 43–51), proves φ.ker = P.subgroupOf (Subgroup.closure (F : Set G)) (hKerEqSubgroupOf,
   w441061, lines 52–54), and finishes via QuotientGroup.quotientKerEquivOfSurjective
   (lines 55–56).

The hypothesis hfin is necessary in theorem 1: for G = Multiplicative ℤ, U = ⊤, and P = ⊥,
(P.subgroupOf U).index = 0 while F = {1} has F.card = 1.

Small cases. In Multiplicative (ZMod 4) with U = ⊤ and P = ⟨ofAdd 2⟩, index = 2; F =
{ofAdd 0, ofAdd 1} has card 2 ≤ 2 and generates U with quotient size 2. When U ≤ P, index = 1;
F = ∅ gives 0 ≤ 1 and F = {1} attains quotient size 1.

Imported directly only by P.M16968 (outside all 56 entry trees).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility.CoverStatement

noncomputable section

variable {G : Type*} [CommGroup G]

theorem card_le_index_of_distinct_cosets (P U : Subgroup G) (hfin : (P.subgroupOf U).index ≠ 0)
    (F : Finset G) (hFSubset2 : ∀ u ∈ F, u ∈ U) (hF : ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ P → u = v) :
    F.card ≤ (P.subgroupOf U).index := by
  classical
  have : Finite (U ⧸ P.subgroupOf U) := Nat.finite_of_card_ne_zero hfin
  let f : F → U ⧸ P.subgroupOf U := fun u => ((⟨u.1, hFSubset2 u.1 u.2⟩ : U) : U ⧸ P.subgroupOf U)
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [f, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      Subgroup.coe_inv] at h
    have h' : b * a⁻¹ ∈ P := by rwa [mul_comm]
    exact Subtype.ext (hF b hb a ha h').symm
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact h1

theorem exists_finset_closure_index_eq (P U : Subgroup G) (hfin : (P.subgroupOf U).index ≠ 0) :
    ∃ F : Finset G, (∀ u ∈ F, u ∈ U) ∧
      Nat.card (Subgroup.closure (F : Set G) ⧸
        P.subgroupOf (Subgroup.closure (F : Set G))) = (P.subgroupOf U).index := by
  classical
  have : Finite (U ⧸ P.subgroupOf U) := Nat.finite_of_card_ne_zero hfin
  have : Fintype (U ⧸ P.subgroupOf U) := Fintype.ofFinite _
  let F : Finset G := Finset.univ.image (fun q : U ⧸ P.subgroupOf U => ((Quotient.out q : U) : G))
  have hFSubset2 : ∀ u ∈ F, u ∈ U := by
    intro u hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu
    exact (Quotient.out q).2
  refine ⟨F, hFSubset2, ?_⟩
  have hV : Subgroup.closure (F : Set G) ≤ U := (Subgroup.closure_le U).mpr hFSubset2
  let φ : Subgroup.closure (F : Set G) →* U ⧸ P.subgroupOf U :=
    (QuotientGroup.mk' (P.subgroupOf U)).comp (Subgroup.inclusion hV)
  have hsurj : Function.Surjective φ := by
    intro q
    have hq : ((Quotient.out q : U) : G) ∈ Subgroup.closure (F : Set G) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))
    refine ⟨⟨_, hq⟩, ?_⟩
    show ((Subgroup.inclusion hV ⟨_, hq⟩ : U) : U ⧸ P.subgroupOf U) = q
    have : (Subgroup.inclusion hV ⟨_, hq⟩ : U) = Quotient.out q := Subtype.ext rfl
    rw [this]
    exact QuotientGroup.out_eq' q
  have hKerEqSubgroupOf : φ.ker = P.subgroupOf (Subgroup.closure (F : Set G)) := by
    ext x
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rw [← hKerEqSubgroupOf]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv

end

end Deduction2.ZetaDivisibility.CoverStatement
