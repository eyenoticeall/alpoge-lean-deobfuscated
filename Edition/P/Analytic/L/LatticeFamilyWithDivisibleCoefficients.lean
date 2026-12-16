/- Reading edition
P.M04815 (project-zeros) · How does a finite-index sublattice of ℤ^ι yield n-divisible coefficients?

Let ι be a finite type with decidable equality, Λ : Submodule ℤ (ι → ℤ), m : ℤ with hm : 0 < m such
that hΛ : ∀ v : ι → ℤ, m • v ∈ Λ, and n : ℤ. Then exists_family_coeffs_dvd_of_smul_mem (w265216,
source lines 14–49) produces b : ι → (ι → ℤ) taking values in Λ such that whenever w ∈ Λ and
c : ι → ℤ satisfy ∑ i, c i • b i = n • w, we have n ∣ c i for every i : ι.

1. Since ℤ is a PID, Submodule.basisOfPid (Pi.basisFun ℤ ι) Λ gives a ℤ-basis B : Fin k → Λ for
   some k : ℕ (line 19).
2. Prove k = Fintype.card ι by antisymmetry (lines 20–36). Submodule.finrank_le Λ gives
   k ≤ Fintype.card ι (lines 22–24). Conversely, the vectors m • Pi.single i 1 lie in Λ by hΛ and
   are ℤ-linearly independent because hm.ne' cancels m in each coordinate, giving Fintype.card ι ≤ k
   via fintype_card_le_finrank (lines 25–36).
3. Fix e : ι ≃ Fin k from Fintype.equivFinOfCardEq hk.symm and set b i = (B (e i) : ι → ℤ)
   (lines 37–38). Thus b is an actual ℤ-basis of Λ reindexed by ι, independent of n, c, and w.
4. Given ∑ j, c j • b j = n • w with w ∈ Λ, lift the equality into Λ via Subtype.ext, apply
   B.repr · (e i), and simplify via Module.Basis.repr_self to obtain c i = n * B.repr ⟨w, hw⟩ (e i),
   witnessing n ∣ c i (lines 39–49).

Boundary cases: n is an arbitrary integer — n = 0 works (∑ c i • b i = 0 forces every c i = 0, so
0 ∣ c i), n = ±1 is trivial, and n < 0 works unchanged. Empty ι is allowed (k = 0, b is empty, and
the divisibility claim is vacuous). The condition 0 < m is used only via hm.ne' (m = 1 gives Λ = ⊤;
m = 0 is excluded since Λ = ⊥ would force b = 0, failing for c = 1, w = 0, n = 2).

Small-case check: for ι = Fin 1, Λ = 2ℤ ⊆ ℤ, m = 2, and n = 3, take b 0 = ![2] (up to sign). If
c 0 • b 0 = 3 • ![2 * k] with k : ℤ, then 2 * c 0 = 6 * k, so c 0 = 3 * k and 3 ∣ c 0.

Used directly only by P.M26586 (line 113) to turn the S-unit valuation lattice into free generators.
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

theorem exists_family_coeffs_dvd_of_smul_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : Submodule ℤ (ι → ℤ))
    {m : ℤ} (hm : 0 < m) (hΛ : ∀ v : ι → ℤ, m • v ∈ Λ) (n : ℤ) :
    ∃ b : ι → (ι → ℤ), (∀ i, b i ∈ Λ) ∧
      ∀ (c : ι → ℤ) (w : ι → ℤ), w ∈ Λ → ∑ i, c i • b i = n • w → ∀ i, n ∣ c i := by
  classical
  obtain ⟨k, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) Λ
  have hk : k = Fintype.card ι := by
    apply le_antisymm
    · have h1 := Submodule.finrank_le Λ
      rw [Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card] at h1
      simpa using h1
    · have hli : LinearIndependent ℤ (fun i : ι => (⟨m • Pi.single i 1, hΛ _⟩ : Λ)) := by
        apply LinearIndependent.of_comp Λ.subtype
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have hj := congrFun hg j
        simp [Finset.sum_apply, Pi.single_apply] at hj
        rcases hj with hj | hj
        · exact hj
        · exact absurd hj hm.ne'
      have h2 := hli.fintype_card_le_finrank
      rw [Module.finrank_eq_card_basis B] at h2
      simpa using h2
  let e : ι ≃ Fin k := Fintype.equivFinOfCardEq hk.symm
  refine ⟨fun i => (B (e i) : ι → ℤ), fun i => (B (e i)).2, ?_⟩
  intro c w hw hsum i
  have key : (∑ j, c j • B (e j) : Λ) = n • (⟨w, hw⟩ : Λ) := by
    apply Subtype.ext
    simpa using hsum
  have h3 : B.repr (∑ j, c j • B (e j)) (e i) = B.repr (n • (⟨w, hw⟩ : Λ)) (e i) := by
    rw [key]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply', Finsupp.smul_apply,
    Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
  exact ⟨_, h3⟩

end

end Deduction2.ZetaDivisibility.CoverStatement
