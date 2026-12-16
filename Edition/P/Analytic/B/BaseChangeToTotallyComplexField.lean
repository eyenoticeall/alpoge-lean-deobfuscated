/- Reading edition
P.M87949 · How does a Hecke character pull back along relative norm to a totally complex field?

Let K'/K be an extension of number fields such that every infinite place of K' is complex, and let
c be a HeckeCharacter K (w043154, P.M33870). The theorem exists_hecke_character_comp_rel_norm
(w323089, source lines 13–78, in namespace Deduction2.ZetaDivisibility = v648205.w538264) builds a
HeckeCharacter K' named e with
  e.modulus = c.modulus.map (algebraMap (𝓞 K) (𝓞 K')),
  e.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I)   for every ideal I of 𝓞 K'.
No Galois hypothesis on K'/K is assumed.

1. Injectivity and coprimality (lines 18–39). Record injectivity hinj of 𝓞 K →+* 𝓞 K', then prove
   hcop: relNorm I is coprime to c.modulus iff I is coprime to c.modulus.map (algebraMap _ _).
   Forward (lines 24–27) pushes x + y = 1 along algebraMap using Ideal.relNorm_le_comap and
   Ideal.mem_map_of_mem. Backward (lines 28–39) takes x ∈ I and y ∈ c.modulus.map _ with x + y = 1
   and uses intNorm x and 1 - intNorm x: the first lies in relNorm I via Ideal.spanNorm_eq and
   Ideal.intNorm_mem_spanNorm, while x - 1 = -y lets intNorm_sub_one_mem_of_sub_one_mem (w228202,
   P.M31908) put intNorm x - 1, hence 1 - intNorm x, in c.modulus.
2. Character fields (lines 40–61). Set supportSet2 (w340140, the finite set of real places where
   the character is odd, line 43) to ∅. Verify mapBot (w980209, actually modulus ≠ ⊥, lines 44–46)
   via hinj; map_top (lines 47–50) via Ideal.relNorm_top; map_mul (lines 51–55) via map_mul;
   norm_le_one (line 56) directly from c; and eq_zero_iff (lines 57–61) via Ideal.relNorm_eq_bot_iff
   and hcop.
3. Ray-class value on principal ideals (lines 62–78). For nonzero a ∈ 𝓞 K' with
   haCond : a - 1 ∈ e.modulus (w350689), the target product over ∅ is 1. Rewrite relNorm (span {a})
   via Ideal.relNorm_singleton, note intNorm a ≠ 0, apply w228202 (P.M31908) and c.map_span, and
   show each factor complexSign (w527396) at a real place v ∈ c.supportSet2 is 1: total positivity
   of (a : K') holds vacuously from hK', so norm_pos_of_totally_positive (w252781, P.M87460) and
   Algebra.algebraMap_intNorm make the real embedding of intNorm a strictly positive.

Boundaries and unused items.
- Uniqueness of e is not stated (though e.toFun and e.modulus are pinned down, and supportSet2 = ∅
  is forced because K' has no real places).
- Import P.M20871 (line 3) is unused in the body.
- Local identifier haCond (w350689, lines 63 and 67) is kept; it names a - 1 ∈ e.modulus.

Small case. For K = ℚ, K' = ℚ(i) (totally complex), and c the modulus-(3) quadratic character with
c.supportSet2 = {v_∞}, e has modulus (3)ℤ[i] and supportSet2 = ∅. At a = 1 + 3i ∈ ℤ[i],
a - 1 = 3i ∈ (3)ℤ[i] and N(a) = 10 > 0 with 10 - 1 = 9 ∈ (3), so e.toFun (span {a}) =
c.toFun (span {10}) = complexSign 10 = 1, matching the empty product.

Downstream. P.M58811 is the sole direct importer (transitively reaching P.M84294, P.M53381,
P.M78248, and P.M58431).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.N.NormOfCongruenceToOne
import P.Analytic.N.NormPositivityOfTotallyPositiveElement

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem exists_hecke_character_comp_rel_norm {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (hK' : ∀ w : InfinitePlace K', w.IsComplex) (c : HeckeCharacter K) :
    ∃ e : HeckeCharacter K', e.modulus = c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) ∧
      ∀ I : Ideal (𝓞 K'), e.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) := RingOfIntegers.algebraMap.injective K K'
  have hcop : ∀ I : Ideal (𝓞 K'), IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus ↔
      IsCoprime I (c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))) := by
    intro I
    rw [Ideal.isCoprime_iff_exists, Ideal.isCoprime_iff_exists]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨algebraMap (𝓞 K) (𝓞 K') x, Ideal.relNorm_le_comap (𝓞 K) I hx,
        algebraMap (𝓞 K) (𝓞 K') y, Ideal.mem_map_of_mem _ hy, ?_⟩
      rw [← map_add, hxy, map_one]
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x, ?_, by ring⟩
      · rw [← Ideal.spanNorm_eq]
        exact Ideal.intNorm_mem_spanNorm (𝓞 K) hx
      · have h1 : x - 1 ∈ c.modulus.map (algebraMap (𝓞 K) (𝓞 K')) := by
          have : x - 1 = -y := by rw [← hxy]; ring
          rw [this]
          exact Submodule.neg_mem _ hy
        have h2 := Deduction2.RayNormReciprocity.intNorm_sub_one_mem_of_sub_one_mem c.modulus h1
        have : 1 - Algebra.intNorm (𝓞 K) (𝓞 K') x = -(Algebra.intNorm (𝓞 K) (𝓞 K') x - 1) := by ring
        rw [this]
        exact Submodule.neg_mem _ h2
  refine ⟨{
    toFun := fun I => c.toFun (Ideal.relNorm (𝓞 K) I)
    modulus := c.modulus.map (algebraMap (𝓞 K) (𝓞 K'))
    supportSet2 := ∅
    mapBot := by
      intro h
      exact c.mapBot ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
    map_top := by
      show c.toFun (Ideal.relNorm (𝓞 K) ⊤) = 1
      rw [Ideal.relNorm_top]
      exact c.map_top
    map_mul := by
      intro I J
      show c.toFun (Ideal.relNorm (𝓞 K) (I * J)) = _
      rw [map_mul]
      exact c.map_mul _ _
    norm_le_one := fun I => c.norm_le_one _
    eq_zero_iff := by
      intro I hI
      have hN : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
      show c.toFun (Ideal.relNorm (𝓞 K) I) = 0 ↔ _
      rw [c.eq_zero_iff _ hN, hcop I]
    map_span := by
      intro a ha haCond
      simp only [Finset.prod_empty]
      rw [Ideal.relNorm_singleton]
      have hb : Algebra.intNorm (𝓞 K) (𝓞 K') a ≠ 0 := Algebra.intNorm_ne_zero.mpr ha
      rw [c.map_span _ hb (Deduction2.RayNormReciprocity.intNorm_sub_one_mem_of_sub_one_mem c.modulus haCond)]
      refine Finset.prod_eq_one fun v _ => ?_
      have hx : ((a : 𝓞 K') : K') ≠ 0 := by
        intro h0
        exact ha (RingOfIntegers.coe_eq_zero_iff.mp h0)
      have hpos := Deduction2.RayNormReciprocity.norm_pos_of_totally_positive (K := K) (E := K') hx
        (fun w hw => absurd hw (not_isReal_iff_isComplex.mpr (hK' w))) v.1 v.2
      have hN : ((Algebra.intNorm (𝓞 K) (𝓞 K') a : 𝓞 K) : K) = Algebra.norm K ((a : 𝓞 K') : K') :=
        Algebra.algebraMap_intNorm a
      rw [hN]
      unfold complexSign
      simp [hpos] }, rfl, fun I => rfl⟩

end

end Deduction2.ZetaDivisibility
