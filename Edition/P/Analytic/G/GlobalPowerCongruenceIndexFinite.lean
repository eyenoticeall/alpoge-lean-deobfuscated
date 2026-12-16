/- Reading edition
P.M47437 · Why does (Kˣ)ⁿ ⊔ localCongruenceInter K S k have finite index when k > v_p(n)?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement), let K be a number field,
let n : ℕ with 0 < n (hn), let ζ : K satisfy IsPrimitiveRoot ζ n (hζ), let
S : Finset (Ideal (𝓞 K)) consist of maximal ideals (hS), and let k : ℕ satisfy the strict bound
primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k for every p ∈ S (hk; P.M51919, line 43).
Writing U_{p,k} := localCongruenceSubgroup K p k (P.M51919, line 20), the sole theorem
power_congruence_index_ne_zero (w632105, source lines 18–66) proves that the join
nthPowerSubgroup K n ⊔ localCongruenceInter K S k (P.M63431, lines 15–18) has nonzero (hence
finite) index in Kˣ. When S = ∅, k = 0 is allowed and the intersection is ⊤ of index 1; when
S ≠ ∅, strictness of hk forces k ≥ 1. No explicit global index bound is stated here, and hn and
hζ enter only through the local result P.M15558.

1. Finite index of the local intersection (source lines 23–35). Define
   H := ⨅ p ∈ S, (nthPowerSubgroup K n ⊔ U_{p,k}). By Finset.induction_on over subsets T ⊆ S,
   every finite sub-intersection has nonzero index: the empty case is ⊤ (line 28), and inserting
   a ∈ S applies Subgroup.index_inf_ne_zero to P.M15558's local_power_congruence_index_le
   (w647300, line 22) and the induction hypothesis (lines 29–35).
2. Local decompositions and weak approximation (source lines 36–48). To show
   H ≤ nthPowerSubgroup K n ⊔ localCongruenceInter K S k, take x ∈ H and choose for each p ∈ S
   elements w_p, z_p ∈ Kˣ with z_p ∈ U_{p,k} and w_p^n · z_p = x (lines 38–46). Extend p ↦ w_p by
   1 outside S and apply P.M21923's exists_approximation_with_prescribed_signs (w435568, line 148)
   with trivial sign target fun _ => 1 (discarding the real-place clause) to obtain b ∈ Kˣ with
   b · w_p⁻¹ ∈ U_{p,k} for every p ∈ S (lines 47–48).
3. Matching the global quotient (source lines 49–64). For each p ∈ S, commutativity of Kˣ gives
   x · (b^n)⁻¹ = z_p · ((b · w_p⁻¹)^n)⁻¹, which lies in U_{p,k} since z_p and b · w_p⁻¹ do. Thus
   x · (b^n)⁻¹ ∈ localCongruenceInter K S k, so x = b^n · (x · (b^n)⁻¹) lies in the join.
4. Conclusion by divisibility (source lines 65–66). Subgroup.index_dvd_of_le says the index of
   the join divides H.index; since H.index ≠ 0 by step 1, the join's index cannot be 0.

Sanity check: take K = ℚ, n = 2, ζ = −1, S = {(2), (3)}, and k = 2 (v_2(2) = 1 < 2,
v_3(2) = 0 < 2). For x = 13, w_2 = 1 gives z_2 = 13 ≡ 1 (mod 4) and w_3 = 2 gives z_3 = 13/4
(13 − 4 = 9). Taking b = 29 gives 29 ≡ 1 (mod 4) and 29 − 2 = 27 ∈ (9), and
13 = 29² · (13/841) with 13 − 841 = −828 = −4 · 9 · 23, so 13/841 ∈ localCongruenceInter ℚ S 2.

Used by 0 internal modules and 1 direct external project-zeros module (P.M16968).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalPowerCongruenceIndexBound
import P.Analytic.W.WeakApproximationWithSigns

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem power_congruence_index_ne_zero {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (k : ℕ)
    (hk : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≠ 0 := by
  classical
  set H : Subgroup Kˣ := ⨅ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k) with hH
  have h1 : ∀ T : Finset (Ideal (𝓞 K)), T ⊆ S →
      (⨅ p ∈ T, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k)).index ≠ 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T haNotMemT ih =>
      intro hT
      rw [Finset.iInf_insert]
      have ha : a ∈ S := hT (Finset.mem_insert_self a T)
      exact Subgroup.index_inf_ne_zero
        (local_power_congruence_index_le hn hζ a (hS a ha) k (hk a ha)).1
        (ih (fun q hq => hT (Finset.mem_insert_of_mem hq)))
  have h2 : H ≤ nthPowerSubgroup K n ⊔ localCongruenceInter K S k := by
    intro x hx
    have hx' : ∀ p ∈ S, ∃ w : Kˣ, ∃ z : Kˣ, z ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k ∧ w ^ n * z = x := by
      intro p hp
      have hxp : x ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
        rw [hH] at hx
        exact (Subgroup.mem_iInf.mp hx p |> Subgroup.mem_iInf.mp) hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hxp
      obtain ⟨w, rfl⟩ := hy
      exact ⟨w, z, hz, hyz⟩
    choose w z hz hwz using hx'
    let a : Ideal (𝓞 K) → Kˣ := fun p => if h : p ∈ S then w p h else 1
    obtain ⟨b, hb, -⟩ := RayNormReciprocity.NormIndex.exists_approximation_with_prescribed_signs S hS (fun _ => k) a (fun _ => 1)
    have hc : x * (b ^ n)⁻¹ ∈ localCongruenceInter K S k := by
      unfold localCongruenceInter
      refine Subgroup.mem_iInf.mpr (fun p => Subgroup.mem_iInf.mpr (fun hp => ?_))
      have hRatioMem : b * (w p hp)⁻¹ ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k := by
        have := hb p hp
        simpa [a, hp] using this
      have hRatioPowMem := Subgroup.pow_mem _ hRatioMem n
      have heq : x * (b ^ n)⁻¹ = z p hp * ((b * (w p hp)⁻¹) ^ n)⁻¹ := by
        rw [← hwz p hp, mul_pow, inv_pow, mul_inv, inv_inv]
        simp only [mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
      rw [heq]
      exact Subgroup.mul_mem _ (hz p hp) (Subgroup.inv_mem _ hRatioPowMem)
    have hBPowMem : b ^ n ∈ nthPowerSubgroup K n := ⟨b, rfl⟩
    have : x = b ^ n * (x * (b ^ n)⁻¹) := by simp
    rw [this]
    exact Subgroup.mul_mem_sup hBPowMem hc
  intro h0
  exact h1 S subset_rfl (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le h2))

end

end Deduction2.ZetaDivisibility.CoverStatement
