/- Reading edition
P.M51364 · How do p-units reduce modulo p^k with kernel inside the level-k congruence subgroup?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction), let K
be a number field, let p : Ideal (𝓞 K) be maximal (hp), and let k : ℕ (k = 0 is allowed). Writing
U_{p,k} := localCongruenceSubgroup K p k (P.M51919, line 20), the main theorem
exists_units_quotient_hom_ker_le (w280025, source lines 26–72) constructs a homomorphism
  f : U_{p,0} →* (𝓞 K ⧸ p^k)ˣ   with   f.ker ≤ U_{p,k}.subgroupOf U_{p,0}.
(The inclusion is in fact an equality and f is surjective, though only f.ker ≤ ... is proved here,
matching P.M33095.) When k = 0, p^0 = ⊤, (𝓞 K ⧸ ⊤)ˣ is trivial, and both sides are all of U_{p,0}.

1. Elements outside p are units mod p^k (isUnit_quotient_mk_of_not_mem, w170556, source lines
   15–24). For x ∉ p, Ideal.IsMaximal.exists_inv_pow yields y ∈ 𝓞 K and i ∈ p^k with y · x + i = 1;
   reducing modulo p^k sends i to 0, showing Ideal.Quotient.mk (p^k) y is a two-sided inverse.
2. Choose local fractions and verify well-definedness (source lines 30–54). Using P.M45720's
   mem_localCongruence_iff (w306059, line 17), choose X u, Y u ∈ 𝓞 K \ p with u · Y u = X u for
   each u ∈ U_{p,0}, and set g x hx := (isUnit_quotient_mk_of_not_mem p hp k x hx).unit (lines
   30–38). Show g is multiplicative on products of elements outside p (hgMapMul, lines 39–43). For
   any other x, y ∉ p with u · y = x, deduce X u · y = x · Y u in 𝓞 K, giving
   g (X u) / g (Y u) = g x / g y via div_eq_div_iff_mul_eq_mul (key, lines 44–54).
3. Build the homomorphism f (source lines 55–64). Set f u := g (X u) / g (Y u). For u, v ∈ U_{p,0},
   primality of p keeps X u · X v and Y u · Y v outside p, with (u · v) · (Y u · Y v) = X u · X v,
   so key, hgMapMul, and div_mul_div_comm yield f (u · v) = f u · f v.
4. Check kernel inclusion (source lines 65–72). If f u = 1, then g (X u) = g (Y u), so X u and
   Y u have equal images in 𝓞 K ⧸ p^k, giving X u − Y u ∈ p^k and u ∈ U_{p,k} via
   mem_localCongruence_iff.

Sanity check: take K = ℚ, p = (3), and k = 2 (|(ℤ/9ℤ)ˣ| = 6). For u = 10 = 10/1, f(10) = 1 mod 9
and 10 − 1 = 9 ∈ (3)². For u = 5/2, since 2 · 5 = 10 ≡ 1 (mod 9), f(5/2) ≡ 5 · 5 = 25 ≡ 7 (mod 9)
≠ 1. At k = 0, p^0 = ℤ, (ℤ/ℤ)ˣ = {1}, and f.ker = U_{(3),0}.subgroupOf U_{(3),0}.

Used by 1 internal module (P.M15558) and 0 direct external modules.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma isUnit_quotient_mk_of_not_mem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) (x : 𝓞 K)
    (hx : x ∉ p) : IsUnit (Ideal.Quotient.mk (p ^ k) x) := by
  have := hp
  obtain ⟨y, i, hi, h⟩ := Ideal.IsMaximal.exists_inv_pow p hx k
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (p ^ k) y) ?_
  have hMkZero : Ideal.Quotient.mk (p ^ k) i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
  have h1 : Ideal.Quotient.mk (p ^ k) (y * x + i) = 1 := by rw [h, map_one]
  rw [map_add, hMkZero, add_zero, map_mul] at h1
  rw [mul_comm]
  exact h1

theorem exists_units_quotient_hom_ker_le (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ∃ f : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 →* (𝓞 K ⧸ p ^ k)ˣ,
      f.ker ≤ (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).subgroupOf (RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0) := by
  have : p.IsPrime := hp.isPrime
  have hrep : ∀ u : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧
      ((u : Kˣ) : K) * (y : K) = (x : K) := fun u => by
    obtain ⟨x, y, hx, hy, he, -⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff p 0 (u : Kˣ)).1 u.2
    exact ⟨x, y, hx, hy, he⟩
  choose X Y hX hY hE using hrep
  set g : ∀ x : 𝓞 K, x ∉ p → (𝓞 K ⧸ p ^ k)ˣ := fun x hx => (isUnit_quotient_mk_of_not_mem p hp k x hx).unit
    with hgDef
  have hg : ∀ x (hx : x ∉ p), ((g x hx : (𝓞 K ⧸ p ^ k)ˣ) : 𝓞 K ⧸ p ^ k) =
      Ideal.Quotient.mk (p ^ k) x := fun x hx => IsUnit.unit_spec _
  have hgMapMul : ∀ x y (hx : x ∉ p) (hy : y ∉ p) (hxy : x * y ∉ p),
      g (x * y) hxy = g x hx * g y hy := by
    intro x y hx hy hxy
    ext
    rw [Units.val_mul, hg x hx, hg y hy, hg _ hxy, map_mul]
  have key : ∀ (u : RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0) (x y : 𝓞 K) (hx : x ∉ p) (hy : y ∉ p),
      ((u : Kˣ) : K) * (y : K) = (x : K) → g (X u) (hX u) / g (Y u) (hY u) = g x hx / g y hy := by
    intro u x y hx hy he
    rw [div_eq_div_iff_mul_eq_mul]
    ext
    rw [Units.val_mul, Units.val_mul, hg _ (hX u), hg _ hy, hg _ hx, hg _ (hY u), ← map_mul,
      ← map_mul]
    congr 1
    apply RingOfIntegers.ext
    push_cast
    linear_combination (-(y : K)) * hE u + ((Y u : 𝓞 K) : K) * he
  refine ⟨MonoidHom.mk' (fun u => g (X u) (hX u) / g (Y u) (hY u)) ?_, ?_⟩
  · intro u v
    show g (X (u * v)) (hX (u * v)) / g (Y (u * v)) (hY (u * v)) =
      g (X u) (hX u) / g (Y u) (hY u) * (g (X v) (hX v) / g (Y v) (hY v))
    have hxm : X u * X v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hX u) (hX v)
    have hYMulNotMem : Y u * Y v ∉ p := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim (hY u) (hY v)
    rw [key (u * v) (X u * X v) (Y u * Y v) hxm hYMulNotMem, hgMapMul _ _ (hX u) (hX v) hxm,
      hgMapMul _ _ (hY u) (hY v) hYMulNotMem, div_mul_div_comm]
    push_cast
    linear_combination ((X v : 𝓞 K) : K) * hE u + (((u : Kˣ) : K) * ((Y u : 𝓞 K) : K)) * hE v
  · intro u hu
    rw [MonoidHom.mem_ker] at hu
    change g (X u) (hX u) / g (Y u) (hY u) = 1 at hu
    rw [div_eq_one] at hu
    have hm : Ideal.Quotient.mk (p ^ k) (X u) = Ideal.Quotient.mk (p ^ k) (Y u) := by
      rw [← hg _ (hX u), ← hg _ (hY u), hu]
    rw [Subgroup.mem_subgroupOf, RayNormReciprocity.NormIndex.mem_localCongruence_iff]
    exact ⟨X u, Y u, hX u, hY u, hE u, Ideal.Quotient.eq.1 hm⟩

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
