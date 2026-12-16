/- Reading edition
P.M37870 (project-zeros) · When does an algebraic integer define an element of sUnitSubgroup K S?

For a number field K, a finite set S : Finset (Ideal (𝓞 K)), x : 𝓞 K, and u : Kˣ with
hu : (u : K) = (x : K), mem_sUnitSubgroup_of_support_subset (w187393, source lines 16–29) shows
that if every maximal ideal q : Ideal (𝓞 K) with Ideal.span {x} ≤ q lies in S, then
u ∈ sUnitSubgroup K S (w066961, P.M51919).

1. Unfold sUnitSubgroup via Subgroup.mem_iInf and fix an ideal q with q.IsMaximal and q ∉ S
   (lines 20–21).
2. Apply Subgroup.subset_closure to the generating pair (x, 1) of localCongruenceSubgroup K q 0
   (lines 22–23):
   - x ∉ q, since x ∈ q would give Ideal.span {x} ≤ q and hence q ∈ S by hx, contradicting q ∉ S
     (lines 24–25).
   - 1 ∉ q by q.IsMaximal.ne_top and Ideal.eq_top_iff_one (lines 26–27).
   - (u : K) * (1 : 𝓞 K) = (x : K) from hu, and x - 1 ∈ q ^ 0 = ⊤ by simp (lines 28–29).

Boundary cases: x ≠ 0 is forced by hu : (u : K) = (x : K) (and never needed separately, since hx
directly gives x ∉ q). S may be empty, in which case hx says no maximal ideal contains
Ideal.span {x} (i.e. x is a unit of 𝓞 K) and u ∈ sUnitSubgroup K ∅. Elements of S are not required
to be maximal.

Small-case check: for K = ℚ, S = {Ideal.span {2}, Ideal.span {3}}, x = 12, and u = 12 ∈ ℚˣ, the only
maximal ideals of ℤ containing (12) are (2) and (3), both in S; for every prime p ∉ {2, 3}, the pair
(12, 1) witnesses 12 ∈ localCongruenceSubgroup ℚ (p) 0.

Used directly only by P.M26586 (lines 70 and 91) for units of 𝓞 K and principal generators of p ^ m.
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

theorem mem_sUnitSubgroup_of_support_subset (S : Finset (Ideal (𝓞 K))) (x : 𝓞 K) (u : Kˣ) (hu : (u : K) = (x : K))
    (hx : ∀ q : Ideal (𝓞 K), q.IsMaximal → Ideal.span {x} ≤ q → q ∈ S) :
    u ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S := by
  classical
  simp only [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqNotMemS⟩
  apply Subgroup.subset_closure
  refine ⟨x, 1, ?_, ?_, ?_, ?_⟩
  · intro hxq
    exact hqNotMemS (hx q hqm ((Ideal.span_singleton_le_iff_mem q).2 hxq))
  · intro h1
    exact hqm.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  · simp [hu]
  · simp

end

end Deduction2.ZetaDivisibility.CoverStatement
