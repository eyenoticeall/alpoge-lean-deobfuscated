/- Reading edition
P.M43566 · How do we form the pointwise product of two Hecke characters?

In project-zeros (namespace Deduction2.ZetaDivisibility, v648205.w538264, source line 5), let
`K : Type` be a number field (line 11). Given `c d : HeckeCharacter K` (w043154, P.M33870, line 2),
`exists_product_character` (w981994, source lines 37–62) constructs `e : HeckeCharacter K` with
`e.modulus = c.modulus * d.modulus` and `∀ I : Ideal (𝓞 K), e.toFun I = c.toFun I * d.toFun I`
(both proved by `rfl`, line 62).

1. Signs square to `1`: `private theorem complexSign_mul_self2` (w460718, source lines 13–15)
   shows `complexSign x * complexSign x = 1` for every `x : ℝ` (w527396; since
   `complexSign x = if 0 < x then 1 else -1`, this holds even at `x = 0`, giving `(-1) * (-1) = 1`).
2. Multiplying sign products over symmetric differences: `private theorem prod_mul_prod_symmDiff`
   (w521875, source lines 17–35) shows that whenever `f : ι → ℂ` satisfies `∀ i, f i * f i = 1`,
     (∏ i ∈ A, f i) * (∏ i ∈ B, f i) = ∏ i ∈ (A \ B) ∪ (B \ A), f i
   for finite sets `A, B`, splitting off `A ∩ B` from each factor (lines 20–25) and canceling
   `(∏ i ∈ A ∩ B, f i) * (∏ i ∈ A ∩ B, f i) = 1` (lines 26–35).
3. Verifying the `HeckeCharacter` fields (lines 40–62): take `toFun I := c.toFun I * d.toFun I`
   (line 42), `modulus := c.modulus * d.modulus` (line 43), and
   `supportSet2 := (c.supportSet2 \ d.supportSet2) ∪ (d.supportSet2 \ c.supportSet2)` (line 44,
   w340140). Non-botness `mapBot` follows from `Ideal.mul_eq_bot` (line 45); `map_top`, `map_mul`,
   and `norm_le_one` follow immediately from `c` and `d` (lines 46–52). For `I ≠ ⊥`, `eq_zero_iff`
   uses `mul_eq_zero`, `c.eq_zero_iff`, `d.eq_zero_iff`, and `IsCoprime.mul_right_iff`
   (lines 53–55). For nonzero `a : 𝓞 K` with `a - 1 ∈ c.modulus * d.modulus`, `Ideal.mul_le_left`
   and `Ideal.mul_le_right` give `a - 1 ∈ c.modulus` and `a - 1 ∈ d.modulus` (lines 57–59), and
   `map_span` closes by `prod_mul_prod_symmDiff` and `complexSign_mul_self2` (lines 60–62).

Small-case check and boundaries: `e.modulus` is the product `c.modulus * d.modulus`, not the lcm
`c.modulus ⊓ d.modulus`, so `e` need not be primitive — for instance, on `K = ℚ` with `c = d` the
Legendre character modulo `(3)` and `supportSet2 = {v_∞}`, `e.modulus = (9)`, `e.supportSet2 = ∅`,
`e (3) = 0`, and `e (a) = 1` for `3 ∤ a`. When `c.modulus = d.modulus = ⊤` and both sign sets are
empty, `e` has modulus `⊤` and `supportSet2 = ∅`.

Imported only by P.M13969 (DescentOfZetaDivisibilityFromAbelianLift).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem complexSign_mul_self2 (x : ℝ) : complexSign x * complexSign x = 1 := by
  unfold complexSign
  split_ifs <;> norm_num

private theorem prod_mul_prod_symmDiff {ι : Type*} [DecidableEq ι] (f : ι → ℂ)
    (hf : ∀ i, f i * f i = 1) (A B : Finset ι) :
    (∏ i ∈ A, f i) * (∏ i ∈ B, f i) = ∏ i ∈ (A \ B) ∪ (B \ A), f i := by
  have hA : ∏ i ∈ A, f i = (∏ i ∈ A \ B, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
      Finset.sdiff_inter_self_left]
  have hB : ∏ i ∈ B, f i = (∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i := by
    rw [Finset.inter_comm, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := A)),
      Finset.sdiff_inter_self_left]
  have hC : (∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hf i
  have hD : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  rw [Finset.prod_union hD, hA, hB]
  calc (∏ i ∈ A \ B, f i) * (∏ i ∈ A ∩ B, f i) * ((∏ i ∈ B \ A, f i) * ∏ i ∈ A ∩ B, f i)
      = (∏ i ∈ A \ B, f i) * (∏ i ∈ B \ A, f i) *
          ((∏ i ∈ A ∩ B, f i) * ∏ i ∈ A ∩ B, f i) := by ring
    _ = (∏ i ∈ A \ B, f i) * ∏ i ∈ B \ A, f i := by rw [hC, mul_one]

theorem exists_product_character (c d : HeckeCharacter K) :
    ∃ e : HeckeCharacter K, e.modulus = c.modulus * d.modulus ∧
      ∀ I : Ideal (𝓞 K), e.toFun I = c.toFun I * d.toFun I := by
  classical
  refine ⟨{
    toFun := fun I => c.toFun I * d.toFun I
    modulus := c.modulus * d.modulus
    supportSet2 := (c.supportSet2 \ d.supportSet2) ∪ (d.supportSet2 \ c.supportSet2)
    mapBot := fun h => (Ideal.mul_eq_bot.1 h).elim c.mapBot d.mapBot
    map_top := by simp [c.map_top, d.map_top]
    map_mul := fun I J => by rw [c.map_mul, d.map_mul]; ring
    norm_le_one := fun I => by
      rw [norm_mul]
      calc ‖c.toFun I‖ * ‖d.toFun I‖ ≤ 1 * 1 :=
            mul_le_mul (c.norm_le_one I) (d.norm_le_one I) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    eq_zero_iff := fun I hI => by
      rw [mul_eq_zero, c.eq_zero_iff I hI, d.eq_zero_iff I hI, IsCoprime.mul_right_iff]
      tauto
    map_span := fun a ha h1 => by
      have hSubOneMemModulusMul : a - 1 ∈ c.modulus * d.modulus := h1
      have hc : a - 1 ∈ c.modulus := Ideal.mul_le_left (I := c.modulus) (J := d.modulus) hSubOneMemModulusMul
      have hd : a - 1 ∈ d.modulus := Ideal.mul_le_right (I := c.modulus) (J := d.modulus) hSubOneMemModulusMul
      show c.toFun _ * d.toFun _ = _
      rw [c.map_span a ha hc, d.map_span a ha hd]
      exact prod_mul_prod_symmDiff _ (fun v => complexSign_mul_self2 _) _ _ }, rfl, fun I => rfl⟩

end

end Deduction2.ZetaDivisibility
