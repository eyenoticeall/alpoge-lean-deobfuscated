/- Reading edition
P.M28751 · Why does lifting Vⁿ ⊔ (C ∩ V) across a ℤ-valued map multiply the index by at most n?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction), this
is a purely group-theoretic lemma. Let G be a commutative group, let n : ℕ with 0 < n (hn), let
g : G →* Multiplicative ℤ (not assumed surjective), and let V, C : Subgroup G satisfy g.ker ≤ V
(hV), C ≤ V (hCLeV), and (Vⁿ ⊔ C.subgroupOf V).index ≠ 0 (hfin), where Vⁿ is the range of
powMonoidHom n on V. The sole theorem index_power_sup_le_mul_of_ker_le (w390380, source lines
12–93) proves
  (Gⁿ ⊔ C).index ≠ 0  ∧  (Gⁿ ⊔ C).index ≤ n · (Vⁿ ⊔ C.subgroupOf V).index.
The hypothesis 0 < n is needed for Euclidean division in step 2 (at n = 0 with G = ℤ and
V = C = 0, G⁰ ⊔ C = 0 has infinite index). Note that the proof names K := Gⁿ ⊔ C (a subgroup, not
a field).

1. Cyclic generator of g.range (source lines 19–30). Set P := Gⁿ, L := P ⊔ V, and K := P ⊔ C.
   Since g.range ≤ Multiplicative ℤ is cyclic, pick a generator r = g y (y ∈ G). For every x ∈ G,
   writing g x = r^k (k : ℤ) puts x · (y^k)⁻¹ ∈ g.ker ≤ V. (If g = 1, then y can be 1 and L = G.)
2. Bound [G : L] ≤ n (source lines 31–58). Show i ↦ y^(i : ℕ) mod L surjects Fin n onto G ⧸ L:
   given x ∈ G with x · (y^k)⁻¹ ∈ V, Euclidean division k = n · (k / n) + (k % n) (using 0 < n)
   factors x = (x · (y^k)⁻¹) · (y^(k / n))^n · y^(k % n), whose first two factors lie in V ≤ L
   and P ≤ L respectively. Hence Finite (G ⧸ L), L.index ≠ 0, and L.index ≤ n.
3. Bound [L : K] by [V : Vⁿ ⊔ C.subgroupOf V] (source lines 59–86). From C ≤ V, get K ≤ L and
   V ⊔ K = L, so K.relIndex L = K.relIndex V (Subgroup.relIndex_sup_right). Since
   Vⁿ ⊔ C.subgroupOf V ≤ K.subgroupOf V, Subgroup.index_dvd_of_le together with hfin gives
   K.relIndex V ≠ 0 and K.relIndex V ≤ (Vⁿ ⊔ C.subgroupOf V).index.
4. Multiply indices (source lines 87–93). Subgroup.relIndex_mul_index hKL gives
   K.relIndex L · L.index = K.index, yielding K.index ≠ 0 and the product bound.

Sanity check (written additively): take G = ℤ × ℤ/4ℤ, n = 2, g(a, b) = 2a (non-surjective),
V = {0} × ℤ/4ℤ, and C = 0. Then 2V + C = {0} × 2ℤ/4ℤ has index 2 in V, and 2G + C = 2ℤ × 2ℤ/4ℤ
has index 4 = 2 · 2 in G. If instead g = 0 and V = G, then [G : L] = 1 ≤ 2 and [G : K] = 4 ≤ 8.

Used by 1 internal module (P.M15558) and 0 direct external modules.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem index_power_sup_le_mul_of_ker_le {G : Type*} [CommGroup G] {n : ℕ} (hn : 0 < n)
    (g : G →* Multiplicative ℤ) (V C : Subgroup G) (hV : g.ker ≤ V) (hCLeV : C ≤ V)
    (hfin : ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index ≠ 0) :
    ((powMonoidHom n : G →* G).range ⊔ C).index ≠ 0 ∧
      ((powMonoidHom n : G →* G).range ⊔ C).index ≤
        n * ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index := by
  classical
  set P : Subgroup G := (powMonoidHom n : G →* G).range with hP
  set L : Subgroup G := P ⊔ V with hL
  set K : Subgroup G := P ⊔ C with hK
  obtain ⟨⟨r, hr⟩, hgen⟩ := IsCyclic.exists_generator (α := g.range)
  obtain ⟨y, hy⟩ := hr
  have hcover : ∀ x : G, ∃ k : ℤ, x * (y ^ k)⁻¹ ∈ V := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨g x, x, rfl⟩)
    refine ⟨k, hV ?_⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hy]
    have hk' : r ^ k = g x := congrArg Subtype.val hk
    rw [hk', mul_inv_cancel]
  have hsurj : Function.Surjective
      (fun i : Fin n => (QuotientGroup.mk (y ^ (i : ℕ)) : G ⧸ L)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
    obtain ⟨k, hk⟩ := hcover x
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hj0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn'.ne'
    have hjn : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn'
    refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
    simp only
    have hQuotientRemEqOne : (QuotientGroup.mk (x * (y ^ k)⁻¹) : G ⧸ L) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right hk)
    have hQuotientPowEqOne : (QuotientGroup.mk ((y ^ (k / (n : ℤ))) ^ n) : G ⧸ L) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_left ⟨y ^ (k / (n : ℤ)), rfl⟩)
    have hyk : y ^ k = (y ^ (k / (n : ℤ))) ^ n * y ^ ((k % (n : ℤ)).toNat) := by
      rw [← zpow_natCast (y ^ (k / (n : ℤ))), ← zpow_mul, ← zpow_natCast y,
        Int.toNat_of_nonneg hj0, ← zpow_add]
      congr 1
      linarith [Int.mul_ediv_add_emod k (n : ℤ)]
    have hx : x = (x * (y ^ k)⁻¹) * y ^ k := by rw [inv_mul_cancel_right]
    rw [hx, QuotientGroup.mk_mul, hQuotientRemEqOne, one_mul, hyk, QuotientGroup.mk_mul, hQuotientPowEqOne, one_mul]
  have hQuotientFinite : Finite (G ⧸ L) := Finite.of_surjective _ hsurj
  have hIndexNeZero : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hIndexLeN : L.index ≤ n := by
    have := Nat.card_le_card_of_surjective _ hsurj
    simpa [Subgroup.index] using this
  have hKL : K ≤ L := sup_le_sup_left hCLeV P
  have hVSupKEqL : V ⊔ K = L := by
    apply le_antisymm
    · exact sup_le le_sup_right hKL
    · exact sup_le (le_trans le_sup_left le_sup_right) le_sup_left
  have hrel : K.relIndex L = K.relIndex V := by
    rw [← hVSupKEqL]
    exact Subgroup.relIndex_sup_right V K
  have hsub : (powMonoidHom n : V →* V).range ⊔ C.subgroupOf V ≤ K.subgroupOf V := by
    apply sup_le
    · rintro ⟨v, hvMemV⟩ ⟨w, hw⟩
      rw [Subgroup.mem_subgroupOf]
      apply Subgroup.mem_sup_left
      refine ⟨(w : G), ?_⟩
      rw [← hw]
      simp
    · intro v hvMemC
      rw [Subgroup.mem_subgroupOf] at hvMemC ⊢
      exact Subgroup.mem_sup_right hvMemC
  have hdvd : (K.subgroupOf V).index ∣ ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index :=
    Subgroup.index_dvd_of_le hsub
  have hRelIndexNe : K.relIndex V ≠ 0 := by
    intro h0
    change (K.subgroupOf V).index = 0 at h0
    rw [h0, zero_dvd_iff] at hdvd
    exact hfin hdvd
  have hRelIndexLe : K.relIndex V ≤ ((powMonoidHom n : V →* V).range ⊔ C.subgroupOf V).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hfin) hdvd
  have hmul := Subgroup.relIndex_mul_index hKL
  rw [hrel] at hmul
  refine ⟨?_, ?_⟩
  · rw [← hmul]
    exact mul_ne_zero hRelIndexNe hIndexNeZero
  · rw [← hmul, mul_comm]
    exact Nat.mul_le_mul hIndexLeN hRelIndexLe

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
