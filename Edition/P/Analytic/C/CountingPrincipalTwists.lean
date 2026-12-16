/- Reading edition
P.M28445 · How many Galois twists of a Hecke character are principal?

In project-zeros (namespace Deduction2.ZetaDivisibility, v648205.w538264, source line 9), let
`K'/K` be a Galois extension of number fields (`K, K' : Type`, line 15) with abelian Galois group
(`hab`). `card_principal_twists_eq` (w533976, source lines 42–81, with `open scoped Classical in`
at line 42) assumes `hr : galoisCharacterRealization` (w590000), `hhk : heckeAnalyticContinuation`
(w632576), `c : HeckeCharacter K` (w043154), a lift `c' : HeckeCharacter K'` satisfying
`hc' : ∀ I, c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I)`, and a family
`d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K` with
`hd : ∀ χ I, (d χ).toFun I = c.toFun I * (realizingHeckeCharacter hr χ).toFun I` (no assumption is
made on the modulus of `d χ`), and proves
  ((Chebotarev.galoisCharacters K K').filter fun χ ↦ (d χ).isPrincipal2).card
    = if c'.isPrincipal2 then 1 else 0   (w203552, v137734).

1. Coprimality helper: `private lemma is_coprime_of_maximal_of_not_le` (w718001, source
   lines 18–23, with `omit [NumberField K] in` at line 18) shows maximal `p` with `¬ m ≤ p` gives
   `IsCoprime p m` (otherwise `p ⊔ m ≠ ⊤` forces `m ≤ p ⊔ m = p`).
2. Principal product implies inverse values at good primes: `private lemma`
   `twisted_principal_inverse_at_prime` (w390206, source lines 25–40) shows that if
   `e.toFun = c.toFun * f.toFun` and `e.isPrincipal2`, then for every maximal `p` with
   `¬ c.modulus * f.modulus ≤ p`, both `c.toFun p * f.toFun p = 1` and `c.toFun p ≠ 0`. Indeed `p`
   is nonzero and coprime to `c.modulus` and `f.modulus` (lines 29–33), so `c p ≠ 0` and `f p ≠ 0`,
   hence `e p ≠ 0` (line 34), forcing `IsCoprime p e.modulus` via `e.eq_zero_iff` (lines 35–37),
   and `e.isPrincipal2` gives `e p = 1` (lines 38–40).
3. Witness extraction `key` (lines 49–56): whenever `(d χ).isPrincipal2`, step 2 at the nonzero
   ideal `a := c.modulus * (realizingHeckeCharacter hr χ).modulus` gives `c p * (real χ) p = 1`
   and `c p ≠ 0` for all maximal `p` with `¬ a ≤ p`.
4. Splitting on `c'.isPrincipal2` (lines 57–81):
   - Principal lift (lines 58–76): `exists_principal_twist_of_lift_principal` (w515752, P.M42917,
     line 58) yields some `χ` with `(d χ).isPrincipal2`. For any other principal twist `ψ`, `key`
     gives `a, b ≠ ⊥`; for every maximal `p` with `¬ a * b ≤ p`, canceling `c p ≠ 0` equates the
     realizations of `ψ` and `χ` at `p` (lines 67–74), so
     `galois_character_eq_of_realizations_agree` (w125151, P.M27498, line 67) gives `ψ = χ`. Thus
     the filtered finset is `{χ}`, of cardinality `1` (lines 59–60).
   - Non-principal lift (lines 77–81): any principal twist `χ` would force `c'.isPrincipal2` via
     `key` and `lift_isPrincipal_of_inverse_twist` (w181578, P.M43478, line 80), contradiction; so
     the filtered finset is empty, of cardinality `0`.

Small-case check and boundaries: for `K' = K` (`Gal = {1}`), `c' = c` and `d 1` matches `c`, so
the count is `1` when `c.isPrincipal2` and `0` otherwise. For a quadratic extension `K'/K` with
`Gal = {1, χ₀}` (`χ₀ ≠ 1`) and `c = realizingHeckeCharacter hr χ₀` (non-principal on `K`, while
`c'` is principal on `K'` because relative norms lie in `ker χ₀`), `d 1` is non-principal and
`d χ₀` is principal, giving count `1`.

Imported only by P.M13969 (DescentOfZetaDivisibilityFromAbelianLift).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.I.InjectivityOfGaloisRealization
import P.Analytic.L.LiftOfInverseTwistIsPrincipal
import P.Analytic.P.PrincipalLiftHasPrincipalTwist

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma is_coprime_of_maximal_of_not_le (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra hSupNeTop
  exact hm (le_sup_right.trans_eq (hp.eq_of_le hSupNeTop le_sup_left).symm)

private lemma twisted_principal_inverse_at_prime (c e f : HeckeCharacter K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.isPrincipal2) (p : Ideal (𝓞 K))
    (hMax7 : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hMax7 (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (is_coprime_of_maximal_of_not_le p c.modulus hMax7 h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (is_coprime_of_maximal_of_not_le p f.modulus hMax7 h2)
  have hNonzero : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact hNonzero ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem card_principal_twists_eq (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (Chebotarev.realizingHeckeCharacter hr χ).toFun I) :
    ((Chebotarev.galoisCharacters K K').filter fun χ ↦ (d χ).isPrincipal2).card = if c'.isPrincipal2 then 1 else 0 := by
  have key : ∀ χ, (d χ).isPrincipal2 → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (Chebotarev.realizingHeckeCharacter hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (Chebotarev.realizingHeckeCharacter hr χ).modulus, ?_, fun p hp hle ↦
      twisted_principal_inverse_at_prime c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.mapBot, (Chebotarev.realizingHeckeCharacter hr χ).mapBot⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := exists_principal_twist_of_lift_principal hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine galois_character_eq_of_realizations_agree hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [Chebotarev.galoisCharacters], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (lift_isPrincipal_of_inverse_twist hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end Deduction2.ZetaDivisibility
