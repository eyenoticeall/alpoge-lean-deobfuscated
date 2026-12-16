/- Reading edition
P.M78780 · Why does every Hecke character have finite order on ideals coprime to its modulus?

In project-zeros (namespace Deduction2.ZetaDivisibility, v648205.w538264, source line 5), let
`K : Type` be a number field (line 11). In P.M33870 (line 2), `HeckeCharacter K` (w043154)
encodes finite-order ray class characters (with real-place signs in `supportSet2`).
`exists_pow_eq_one_on_coprime` (v553956, source lines 37–81) produces a uniform `n : ℕ` with
`0 < n` — namely `n = h * (2 * φ)` where `h = Nat.card (ClassGroup (𝓞 K))` and
`φ = Nat.card (𝓞 K ⧸ c.modulus)ˣ` (line 44) — such that `c.toFun I ^ n = 1` for every
`I : Ideal (𝓞 K)` with `I ≠ ⊥` and `IsCoprime I c.modulus`.

1. Powers of ideals: `private theorem hecke_character_map_pow` (w094174, source lines 13–17)
   proves `c.toFun (J ^ k) = c.toFun J ^ k` by induction on `k`, using `c.map_top` at `k = 0`
   (line 16) and `c.map_mul` at `k + 1` (line 17).
2. Squares of congruent generators: `private theorem toFun_span_sq_eq_one` (w063713, source
   lines 19–35) shows that for `γ : 𝓞 K` with `γ ≠ 0` and `γ - 1 ∈ c.modulus`,
   `c.toFun (Ideal.span {γ ^ 2}) = 1`. Since `γ ^ 2 - 1 = (γ - 1) * (γ + 1) ∈ c.modulus`
   (lines 21–24), `c.map_span` evaluates `c` as the product of `complexSign (ψ γ ^ 2)` over
   `c.supportSet2` (lines 25–34). Because `γ ≠ 0`, each real embedding `ψ γ` is nonzero, so
   `0 < (ψ γ) ^ 2` (lines 29–32) and every sign equals `1` (line 35).
3. Killing the ideal class (lines 40–63): since `c.modulus ≠ ⊥`, `𝓞 K ⧸ c.modulus` is finite
   (`Ideal.finiteQuotientOfFreeOfNeBot`, lines 40–41), so `0 < h` and `0 < φ` (lines 42–43),
   giving `0 < h * (2 * φ)` (line 44). For `I ≠ ⊥` coprime to `c.modulus`, `pow_card_eq_one'` in
   `ClassGroup (𝓞 K)` makes `I ^ h` principal: `I ^ h = Ideal.span {α}` with `α ≠ 0` (lines 46–63).
4. Killing the residue class (lines 64–81): `hcop.pow_left` gives `IsCoprime (span {α}) c.modulus`
   (line 64), so `1 ∈ span {α} ⊔ c.modulus` produces a unit image of `α` in `𝓞 K ⧸ c.modulus`
   (lines 65–74). By `pow_card_eq_one'` in `(𝓞 K ⧸ c.modulus)ˣ`, `α ^ φ - 1 ∈ c.modulus`
   (lines 75–79). Rewriting `c.toFun I ^ (h * (2 * φ)) = c.toFun (span {(α ^ φ) ^ 2})` (line 80)
   and applying `toFun_span_sq_eq_one` to `γ = α ^ φ ≠ 0` finishes (line 81).

Small-case check and boundaries: for `K = ℚ` and the primitive character mod `(4)` (exact order
`2`), `h = 1` and `φ = 2`, giving the valid exponent `n = 1 * (2 * 2) = 4`. For `c.modulus = ⊤`
on `K = ℚ`, `h = 1` and `φ = |(ℤ/1ℤ)ˣ| = 1`, giving `n = 2 > 0`. Both `I ≠ ⊥` (to form
`ClassGroup.mk0`) and `IsCoprime I c.modulus` (else `c.toFun I = 0` and `0 ^ n = 0 ≠ 1`) are
essential.

Imported only by P.M58811 (EveryHeckeCharacterDividesSomeZeta), which scales `n` by `3` so
`3 ≤ n * 3` before adjoining a primitive root of unity.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem hecke_character_map_pow (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (k : ℕ) :
    c.toFun (J ^ k) = c.toFun J ^ k := by
  induction k with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem toFun_span_sq_eq_one (c : HeckeCharacter K) (γ : 𝓞 K) (hGammaNe8 : γ ≠ 0)
    (hγ : γ - 1 ∈ c.modulus) : c.toFun (Ideal.span {γ ^ 2}) = 1 := by
  have hβ : γ ^ 2 - 1 ∈ c.modulus := by
    have e : γ ^ 2 - 1 = (γ - 1) * (γ + 1) := by ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hγ
  rw [c.map_span _ (pow_ne_zero _ hGammaNe8) hβ]
  apply Finset.prod_eq_one
  intro v _
  unfold complexSign
  have hK : (γ : K) ≠ 0 := by exact_mod_cast hGammaNe8
  have hEmbedNeZero : embedding_of_isReal v.2 (γ : K) ≠ 0 := (map_ne_zero _).mpr hK
  have hpos : 0 < embedding_of_isReal v.2 (γ : K) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hEmbedNeZero))
  push_cast
  rw [map_pow]
  simp [hpos]

theorem exists_pow_eq_one_on_coprime (c : HeckeCharacter K) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1 := by
  classical
  have : Finite (𝓞 K ⧸ c.modulus) :=
    Ideal.finiteQuotientOfFreeOfNeBot c.modulus c.mapBot
  have hh : 0 < Nat.card (ClassGroup (𝓞 K)) := Nat.card_pos
  have hφ : 0 < Nat.card (𝓞 K ⧸ c.modulus)ˣ := Nat.card_pos
  refine ⟨Nat.card (ClassGroup (𝓞 K)) * (2 * Nat.card (𝓞 K ⧸ c.modulus)ˣ), by positivity, ?_⟩
  intro I hI hcop
  have hI0 : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  have hPowMemNonZeroDiv : I ^ Nat.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hI0 _
  have hPowPrincipal : Submodule.IsPrincipal (I ^ Nat.card (ClassGroup (𝓞 K))) := by
    rw [← ClassGroup.mk0_eq_one_iff hPowMemNonZeroDiv]
    have e : ClassGroup.mk0 ⟨I ^ Nat.card (ClassGroup (𝓞 K)), hPowMemNonZeroDiv⟩ =
        ClassGroup.mk0 ⟨I, hI0⟩ ^ Nat.card (ClassGroup (𝓞 K)) := by
      rw [← map_pow]
      rfl
    rw [e, pow_card_eq_one']
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 K, I ^ Nat.card (ClassGroup (𝓞 K)) = Ideal.span {α} :=
    ⟨Submodule.IsPrincipal.generator _,
      (Submodule.IsPrincipal.span_singleton_generator (I ^ Nat.card (ClassGroup (𝓞 K)))).symm⟩
  have hPowNeBot : I ^ Nat.card (ClassGroup (𝓞 K)) ≠ ⊥ := pow_ne_zero _ hI
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hPowNeBot
    rw [hα]
    simp
  have hSpanCoprime : IsCoprime (Ideal.span {α}) c.modulus := hα ▸ hcop.pow_left
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {α} ⊔ c.modulus := by
    rw [Ideal.isCoprime_iff_sup_eq.mp hSpanCoprime]
    exact Submodule.mem_top
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp h1
  have hu : IsUnit (Ideal.Quotient.mk c.modulus α) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk c.modulus a) ?_
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk c.modulus), Ideal.Quotient.eq]
    have e : a * α - 1 = -b := by rw [← hab]; ring
    rw [e]
    exact neg_mem hb
  have hPowSubOneMem : α ^ Nat.card (𝓞 K ⧸ c.modulus)ˣ - 1 ∈ c.modulus := by
    rw [← Ideal.Quotient.eq, map_pow, map_one]
    have e := congrArg Units.val (pow_card_eq_one' (x := hu.unit))
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at e
    exact e
  rw [← hecke_character_map_pow, pow_mul, hα, Ideal.span_singleton_pow, pow_mul']
  exact toFun_span_sq_eq_one c _ (pow_ne_zero _ hα0) hPowSubOneMem

end

end Deduction2.ZetaDivisibility
