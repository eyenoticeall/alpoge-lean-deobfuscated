/- Reading edition
P.M33095 · How does a map to a finite abelian group bound the index of Vⁿ ⊔ C?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction), this
is a purely group-theoretic lemma with no number-field input. Let V and A be commutative groups
with [Finite A], let n : ℕ (n = 0 is allowed), let f : V →* A (not assumed surjective), and let
C : Subgroup V satisfy f.ker ≤ C (hC). The sole theorem index_power_sup_le_card_torsion (w162169,
source lines 12–58) proves
  ((powMonoidHom n : V →* V).range ⊔ C).index ≠ 0  ∧  index ≤ Nat.card {a : A // a^n = 1}.
Here V itself need not be finite. When n = 0, V⁰ = ⊥ and {a : A // a^0 = 1} is all of A, so the
bound reduces to C.index ≤ |A|.

1. Pull back n-th powers along f (source lines 17–36). Set g : f.range →* f.range to be
   powMonoidHom n and write Vⁿ := (powMonoidHom n : V →* V).range. Prove
   Vⁿ ⊔ f.ker = g.range.comap f.rangeRestrict: forward inclusion maps w^n to (f w)^n and f.ker to
   1 = 1^n; conversely, if f y = (f w)^n (lifting via f.rangeRestrict_surjective), rewrite
   y = w^n · ((w^n)⁻¹ · y) with the second factor in f.ker.
2. Identify the index with |g.ker| (source lines 37–43). Since f.rangeRestrict is surjective,
   (Vⁿ ⊔ f.ker).index = g.range.index. Applying Lagrange's theorem (Subgroup.card_mul_index) to
   both g.range and g.ker inside the finite group f.range, together with Subgroup.index_ker
   (g.ker.index = Nat.card g.range), gives |g.range| · g.range.index = |g.range| · |g.ker|;
   cancelling 0 < Nat.card g.range yields (Vⁿ ⊔ f.ker).index = Nat.card g.ker.
3. Bound |g.ker| by n-torsion in A (source lines 44–50). Embed g.ker into {a : A // a^n = 1} by
   sending ⟨⟨a, _⟩, ha⟩ to a; since A is finite, Nat.card g.ker ≤ Nat.card {a : A // a^n = 1}.
4. Pass from f.ker to C (source lines 51–58). Nat.card_pos gives (Vⁿ ⊔ f.ker).index ≠ 0. Because
   Vⁿ ⊔ f.ker ≤ Vⁿ ⊔ C, Subgroup.index_dvd_of_le gives (Vⁿ ⊔ C).index ∣ (Vⁿ ⊔ f.ker).index,
   forcing (Vⁿ ⊔ C).index ≠ 0 and (Vⁿ ⊔ C).index ≤ (Vⁿ ⊔ f.ker).index ≤ Nat.card {a // a^n = 1}.

Sanity check (written additively): take V = ℤ, A = ℤ/4ℤ × ℤ/2ℤ (|A| = 8), f(m) = (m mod 4, 0)
(non-surjective, f.range ≅ ℤ/4ℤ), C = f.ker = 4ℤ, and n = 2. Then 2ℤ + 4ℤ = 2ℤ has index 2 =
|g.ker|, while {a ∈ A : 2a = 0} has size 4, giving 2 ≤ 4. At n = 0, C.index = 4 ≤ 8 = |A|.

Used by 1 internal module (P.M15558) and 0 direct external modules.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem index_power_sup_le_card_torsion {V A : Type*} [CommGroup V] [CommGroup A] [Finite A] (n : ℕ)
    (f : V →* A) (C : Subgroup V) (hC : f.ker ≤ C) :
    ((powMonoidHom n : V →* V).range ⊔ C).index ≠ 0 ∧
      ((powMonoidHom n : V →* V).range ⊔ C).index ≤ Nat.card {a : A // a ^ n = 1} := by
  classical
  let g : f.range →* f.range := powMonoidHom n
  have hPK : (powMonoidHom n : V →* V).range ⊔ f.ker = g.range.comap f.rangeRestrict := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨f.rangeRestrict w, by simp [g]⟩
      · intro y hy
        refine ⟨1, ?_⟩
        apply Subtype.ext
        simp only [g, map_one, OneMemClass.coe_one, MonoidHom.coe_rangeRestrict]
        exact ((MonoidHom.mem_ker).mp hy).symm
    · intro y hy
      obtain ⟨b, hb⟩ := hy
      obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective b
      have hy' : y = w ^ n * ((w ^ n)⁻¹ * y) := (mul_inv_cancel_left _ _).symm
      rw [hy']
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨w, rfl⟩) (Subgroup.mem_sup_right ?_)
      have h1 := congrArg Subtype.val hb
      simp only [g, powMonoidHom_apply, SubgroupClass.coe_pow, MonoidHom.coe_rangeRestrict] at h1
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, h1, inv_mul_cancel]
  have hidx : ((powMonoidHom n : V →* V).range ⊔ f.ker).index = Nat.card g.ker := by
    rw [hPK, Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective]
    have h1 := Subgroup.card_mul_index g.range
    have h3 := Subgroup.card_mul_index g.ker
    rw [Subgroup.index_ker] at h3
    have hpos : 0 < Nat.card g.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (h3.symm.trans (mul_comm _ _)))
  have hKerCardLeRootsCard : Nat.card g.ker ≤ Nat.card {a : A // a ^ n = 1} := by
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1.1, ?_⟩) ?_
    · have h := congrArg Subtype.val ((MonoidHom.mem_ker).mp x.2)
      simpa [g] using h
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h)
  have hpos : ((powMonoidHom n : V →* V).range ⊔ f.ker).index ≠ 0 := by
    rw [hidx]; exact Nat.card_pos.ne'
  have hdvd : ((powMonoidHom n : V →* V).range ⊔ C).index ∣
      ((powMonoidHom n : V →* V).range ⊔ f.ker).index :=
    Subgroup.index_dvd_of_le (sup_le_sup_left hC _)
  refine ⟨fun h => hpos ?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd).trans (hidx ▸ hKerCardLeRootsCard)⟩
  rw [h] at hdvd
  exact zero_dvd_iff.mp hdvd

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
