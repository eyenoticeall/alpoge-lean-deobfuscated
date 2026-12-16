/- Reading edition
P.M58947 · Why is a single-generator Kummer extension cyclic over a field with ζ_n?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement, v648205.w538264.w107924,
source line 8), let `L/K` be a Galois extension of number fields (`K, L : Type`, line 14). Given
`n : ℕ` with `hn : 0 < n`, `hζ : IsPrimitiveRoot ζ n` (`ζ : K`), and `w : Kˣ` with
`h : IsKummerGenerated K n L {w}` (w777038, P.M63431, line 6), `isCyclic_gal_of_single_generator`
(w454474, source lines 16–63) proves `IsCyclic Gal(L/K)`.

1. Classifying `n`-th roots (lines 19–38): `h.1` yields `α : L` with `α ^ n = algebraMap K L w`
   (line 20). Since `w : Kˣ` is nonzero and `0 < n`, `algebraMap K L w ≠ 0` and `α ≠ 0`
   (lines 21–26). Injectivity of `algebraMap K L` gives `IsPrimitiveRoot (algebraMap K L ζ) n`
   (line 27). For any `β : L` with `β ^ n = algebraMap K L w`, `(β / α) ^ n = 1`, so
   `β / α = (algebraMap K L ζ) ^ i` for some `i`, giving `hRootUniq`: `β = algebraMap K L c * α`
   with `c = ζ ^ i ∈ K` (lines 28–34). Applying this to `σ α` expresses every `σ : Gal(L/K)` as
   `σ α = algebraMap K L c * α` for some `c : K` (lines 35–38).
2. Kummer homomorphism (lines 39–50): define `f : Gal(L/K) →* L` by `f σ = σ α / α` (line 40).
   Then `f 1 = α / α = 1` (lines 41–43). Writing `τ α = algebraMap K L c * α` and
   `σ α = algebraMap K L d * α` with `c, d ∈ K`, `σ` fixes `c` (`AlgEquiv.commutes`), so
   `σ (τ α) / α = (σ α / α) * (τ α / α)` (lines 44–50).
3. Injectivity and cyclicity (lines 51–63): if `f σ = 1`, then `σ α = α` (lines 54–56). By
   `hRootUniq`, every `β : L` with `β ^ n = algebraMap K L w` is a `K`-scalar multiple of `α`, so
   `σ` fixes `β` and `h.2` forces `σ = 1` (lines 57–62). Because `f : Gal(L/K) →* L` is injective
   (and `Gal(L/K)` is finite), `isCyclic_of_injective_ringHom f hf` gives `IsCyclic Gal(L/K)`
   (line 63).

Small-case check and boundaries: `|Gal(L/K)|` only divides `n`, not necessarily equal to `n` (for
`w = 1` or `n = 1`, `Gal(L/K)` is trivial, hence cyclic). For `K = ℚ`, `n = 2`, `ζ = −1`, `w = 2`,
`L = ℚ(√2)`, `f` maps `√2 ↦ −√2` to `−1`, giving `Gal(L/K) ≃ ℤ/2ℤ`. Dropping `hζ` breaks the
result: for `K = ℚ`, `n = 3`, `w = 2`, `ℚ(2^(1/3), ζ₃)/ℚ` has non-cyclic Galois group `S₃`. Both
`0 < n` and `w : Kˣ` (`w ≠ 0`) ensure `α ≠ 0` so division by `α` is valid.

Imported only by P.M70874 (LocalPowerSUnitsAreGlobalPowers).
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

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem isCyclic_gal_of_single_generator {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {w : Kˣ} (h : IsKummerGenerated K n L {w}) : IsCyclic Gal(L/K) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have hw0 : (algebraMap K L (w : K)) ≠ 0 := by
    rw [map_ne_zero]; exact w.ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact hw0 hα.symm
  have hMappedPrimitiveRoot : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have hRootUniq : ∀ β : L, β ^ n = algebraMap K L (w : K) → ∃ c : K, β = algebraMap K L c * α := by
    intro β hβ
    have h1 : (β / α) ^ n = 1 := by
      rw [div_pow, hβ, hα, div_self hw0]
    obtain ⟨i, -, hi⟩ := hMappedPrimitiveRoot.eq_pow_of_pow_eq_one h1
    refine ⟨ζ ^ i, ?_⟩
    rw [map_pow, hi, div_mul_cancel₀ _ hα0]
  have hσ : ∀ σ : Gal(L/K), ∃ c : K, σ α = algebraMap K L c * α := by
    intro σ
    apply hRootUniq
    rw [← map_pow, hα, AlgEquiv.commutes]
  let f : Gal(L/K) →* L :=
    { toFun := fun σ => σ α / α
      map_one' := by
        simp only [AlgEquiv.one_apply]
        exact div_self hα0
      map_mul' := by
        intro σ τ
        obtain ⟨c, hc⟩ := hσ τ
        obtain ⟨d, hd⟩ := hσ σ
        simp only [AlgEquiv.mul_apply]
        rw [hc, map_mul, AlgEquiv.commutes, hd]
        field_simp }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hfix : σ α = α := by
      have : σ α / α = 1 := hσ1
      rwa [div_eq_one_iff_eq hα0] at this
    apply h.2 σ
    rintro β ⟨u, hu, hβ⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    obtain ⟨c, hc⟩ := hRootUniq β hβ
    rw [hc, map_mul, AlgEquiv.commutes, hfix]
  exact isCyclic_of_injective_ringHom f hf

end

end Deduction2.ZetaDivisibility.CoverStatement
