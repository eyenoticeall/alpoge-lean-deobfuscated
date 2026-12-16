/- Reading edition
P.M77630 · Why does analytic divisibility into a Dedekind zeta function transfer ERH to GRH?

Assume hERH : internalERH (w740790, P.M33870) and h : dividesDedekindZeta c M (w305961, P.M60344)
for a HeckeCharacter K named c (w043154) and a number field M. The theorem
satisfiesGRH_of_dividesDedekindZeta (w622888, source lines 12–33, in namespace
Deduction2.ZetaDivisibility = v648205.w538264) proves c.satisfiesGRH (w124057, P.M20871). No
[Algebra K M] instance is needed, and internalERH is taken as a hypothesis rather than proved here.

1. Unpack witnesses (lines 14–16). From h take entire functions f, E, g : ℂ → ℂ with
   f s = (if c.isPrincipal2 then s - 1 else 1) * c.lSeries s for Re s > 1, hENeZero : E s ≠ 0 for
   Re s > 0 (w701250), and hZetaDivEq : f s * g s = E s * ((s - 1) * dedekindZeta M s) for Re s > 1
   (w759487). From hERH M take Z : ℂ → ℂ with hZDiff : Differentiable ℂ Z (w675658),
   hZEq : Z s = (s - 1) * dedekindZeta M s for Re s > 1 (w025614), and hZZeroRe : 0 < Re s →
   Z s = 0 → Re s = 1 / 2 (w822317). Use f to witness c.satisfiesGRH.
2. Analytic continuation of the identity (lines 17–30). Given s with hs : 0 < s.re and
   hfsZero : f s = 0 (w596599), define the difference t ↦ f t * g t - E t * Z t. It is entire
   (lines 18–19), hence AnalyticOnNhd ℂ _ Set.univ (lines 20–21). On the open half-plane
   {t | 1 < t.re}, which contains the basepoint 2 : ℂ (lines 22–23), hZEq and hZetaDivEq make the
   difference vanish identically, so it is eventually zero in nhds (2 : ℂ) (lines 24–28). The
   identity theorem eqOn_zero_of_preconnected_of_eventuallyEq_zero on the preconnected set Set.univ
   gives hDiffZeroAtS : f s * g s - E s * Z s = 0 (w579418, lines 29–30).
3. Locate the zero (lines 31–33). Substituting f s = 0 leaves E s * Z s = 0 (line 31). Since
   hENeZero s hs gives E s ≠ 0, we get Z s = 0 (line 32), and hZZeroRe s hs gives s.re = 1 / 2
   (line 33).

Boundaries and local renames.
- Both satisfiesGRH and internalERH cover the whole open right half-plane 0 < s.re (including
  s.re ≥ 1), so the proof also rules out zeros of f on Re s ≥ 1. For s.re ≤ 0, satisfiesGRH makes
  no claim and dividesDedekindZeta permits E s = 0.
- Renamed proof-local identifiers (leaving signature binder hERH, w673464, untouched): w701250
  hESpec → hENeZero, w759487 hGSpec → hZetaDivEq, w675658 hZProp → hZDiff, w822317 hZeroSet →
  hZZeroRe, w596599 hProdVanish → hfsZero (it is f s = 0, not a product vanishing), and w579418
  hEqOnZero → hDiffZeroAtS (evaluation at s, not EqOn).

Small case. For K = M = ℚ and the trivial character c of modulus ⊤, c.isPrincipal2 holds and
f = Z, E = 1, g = 1 witness dividesDedekindZeta c ℚ; the difference f * 1 - 1 * Z is identically 0,
so f s = 0 with 0 < s.re immediately gives Z s = 0 and s.re = 1 / 2.

Downstream. P.M84294 is the sole direct importer (transitively reaching P.M53381, P.M78248, and
P.M58431).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem satisfiesGRH_of_dividesDedekindZeta (hERH : internalERH) {K : Type} [Field K] [NumberField K]
    {c : HeckeCharacter K} {M : Type} [Field M] [NumberField M] (h : dividesDedekindZeta c M) : c.satisfiesGRH := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hENeZero, hZetaDivEq⟩ := h
  obtain ⟨Z, hZDiff, hZEq, hZZeroRe⟩ := hERH M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs hfsZero
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul hZDiff)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have hEventuallyZero : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [hZEq t ht', hZetaDivEq t ht', sub_self]
  have hDiffZeroAtS := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hEventuallyZero (Set.mem_univ s)
  simp only [Pi.zero_apply, hfsZero, zero_mul, zero_sub, neg_eq_zero] at hDiffZeroAtS
  have hZsZero : Z s = 0 := (mul_eq_zero.mp hDiffZeroAtS).resolve_left (hENeZero s hs)
  exact hZZeroRe s hs hZsZero

end

end Deduction2.ZetaDivisibility
