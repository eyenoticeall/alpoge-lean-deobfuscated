/- Reading edition
P.M74590 · How many n-th roots of unity lie in (𝓞 K ⧸ p^k)ˣ when k ≥ v_p(n)?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction), let K
be a number field, let n : ℕ with 0 < n (hn), let z : 𝓞 K satisfy IsPrimitiveRoot z n (hz), let
p : Ideal (𝓞 K) be maximal (hp), and let k : ℕ satisfy the non-strict bound v ≤ k (hk), where
v := primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p (P.M51919, line 43). The sole theorem
card_roots_quotient_pow_le (v082852, source lines 15–59) proves
  Nat.card {x : (𝓞 K ⧸ p^k)ˣ // x^n = 1} ≤ n · Ideal.absNorm p ^ v.
When v = 0, k = 0 is allowed (p^0 = ⊤, giving the trivial quotient of size 1 ≤ n); when k = v,
k − v = 0 and the submodule M below is all of 𝓞 K ⧸ p^v of cardinality Ideal.absNorm p ^ v.

1. Proximity to a power of z (source lines 21–33). Set M := Submodule.map (p^k).mkQ (p^(k − v)),
   the image of p^(k − v) inside 𝓞 K ⧸ p^k. For each x ∈ (𝓞 K ⧸ p^k)ˣ with x^n = 1, lift x to
   y : 𝓞 K; then y^n − 1 ∈ p^k, so P.M42620's exists_root_of_unity_near (w140690, line 60) yields
   j : Fin n with y − z^j ∈ p^(k − v), hence (x : 𝓞 K ⧸ p^k) − mk (z^j) ∈ M.
2. Cardinality and finiteness of M (source lines 34–48). Since p^k ≤ p^(k − v), third-isomorphism
   counting (Submodule.card_quotient_mul_card_quotient) gives
   Nat.card M · N(p)^(k − v) = N(p)^k, where N(p) := Ideal.absNorm p. Because p is maximal and
   𝓞 K is not a field, p ≠ ⊥ and N(p) ≠ 0; rewriting N(p)^k = N(p)^v · N(p)^(k − v) via hk and
   cancelling N(p)^(k − v) > 0 gives Nat.card M = N(p)^v, hence Finite M (and Finite (Fin n × M)).
3. Inject into Fin n × M (source lines 49–56). Choose j x for each n-th root x and define
   f x := (j x, (x : 𝓞 K ⧸ p^k) − mk (z^(j x))). If f x = f x', then j x = j x', so
   sub_left_injective gives x = x'.
4. Count (source lines 57–59). Nat.card_le_card_of_injective f hf yields
   Nat.card {x : (𝓞 K ⧸ p^k)ˣ // x^n = 1} ≤ Nat.card (Fin n × M) = n · N(p)^v.

Sanity check: take K = ℚ, n = 2, z = −1, and p = (2) (v = 1, N(p) = 2), so n · N(p)^v = 4. For
k = 3, all 4 units {1, 3, 5, 7} of (ℤ/8ℤ)ˣ satisfy x² = 1 (4 ≤ 4, tight); for k = 2, {1, 3} gives
2 ≤ 4; for k = 1, {1} gives 1 ≤ 4. For p = (3) (v = 0) and k = 0, (ℤ/ℤ)ˣ = {1} gives 1 ≤ 2.

Used by 1 internal module (P.M15558) and 0 direct external modules.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.V.ValuationAndRootsOfUnityApproximation

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem card_roots_quotient_pow_le {n : ℕ} (hn : 0 < n) {z : 𝓞 K} (hz : IsPrimitiveRoot z n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p ≤ k) :
    Nat.card {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} ≤
      n * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  set v := RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p with hMultDef
  let M : Submodule (𝓞 K) (𝓞 K ⧸ p ^ k) := Submodule.map (p ^ k).mkQ (p ^ (k - v))
  have key : ∀ x : {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1}, ∃ j : Fin n,
      ((x.1 : 𝓞 K ⧸ p ^ k) - Ideal.Quotient.mk (p ^ k) (z ^ (j : ℕ))) ∈ M := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 : 𝓞 K ⧸ p ^ k)
    have hPowSubOneMem : y ^ n - 1 ∈ p ^ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hy,
        ← Units.val_pow_eq_pow_val, x.2, Units.val_one, sub_self]
    obtain ⟨j, hj, hmem⟩ := exists_root_of_unity_near hn hz p hp k hk y hPowSubOneMem
    refine ⟨⟨j, hj⟩, Submodule.mem_map.mpr ⟨y - z ^ j, hmem, ?_⟩⟩
    rw [← hy, ← map_sub]
    rfl
  have hcard : Nat.card M * Ideal.absNorm p ^ (k - v) = Ideal.absNorm p ^ k := by
    have := Submodule.card_quotient_mul_card_quotient (p ^ (k - v)) (p ^ k)
      (Ideal.pow_le_pow_right (Nat.sub_le k v))
    rw [← map_pow, ← map_pow, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact this
  have hN : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have hM : Nat.card M = Ideal.absNorm p ^ v := by
    have h2 : Ideal.absNorm p ^ k = Ideal.absNorm p ^ v * Ideal.absNorm p ^ (k - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2] at hcard
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ hN)) hcard
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; exact pow_ne_zero _ hN)
  choose j hj using key
  let f : {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} → Fin n × M := fun x => (j x, ⟨_, hj x⟩)
  have hf : Function.Injective f := by
    intro x x' hxx
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hxx
    obtain ⟨h1, h2⟩ := hxx
    rw [h1] at h2
    exact Subtype.ext (Units.ext (sub_left_injective h2))
  calc Nat.card {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} ≤ Nat.card (Fin n × M) :=
        Nat.card_le_card_of_injective f hf
    _ = n * Ideal.absNorm p ^ v := by rw [Nat.card_prod, Nat.card_fin, hM]

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
