/- Reading edition
P.M09203 (project-zeros) · Why is the S-unit subgroup of Kˣ closed under taking positive roots?

For a number field K, a finite set S : Finset (Ideal (𝓞 K)), a natural number n with hn : 0 < n,
and β : Kˣ, mem_sUnitSubgroup_of_pow_mem (w434460, source lines 17–63) proves that if
β ^ n ∈ sUnitSubgroup K S (w066961, P.M51919), then β ∈ sUnitSubgroup K S.

1. Unfold sUnitSubgroup via Subgroup.mem_iInf and fix an ideal q : Ideal (𝓞 K) with
   q.IsMaximal ∧ q ∉ S. Because 𝓞 K is not a field (RingOfIntegers.not_isField K), q ≠ ⊥, giving
   a height-one prime v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) (lines 20–28; the local rfl
   hIdealEqQ at line 27 is unused).
2. Rewrite membership in localCongruenceSubgroup K q 0 via mem_localCongruence_iff (w306059,
   P.M45720) to get x, y ∉ q with (β ^ n : K) * y = x. By valuation_eq_one_iff_notMem, both x and y
   have v-adic valuation 1, so v.valuation K (β : K) ^ n = 1 (lines 29–41).
3. Using n ≠ 0 from hn, apply lt_trichotomy to v.valuation K (β : K) against 1: strict inequality
   < 1 contradicts pow_lt_one₀ and > 1 contradicts one_lt_pow₀, leaving v.valuation K (β : K) = 1
   (lines 42–53).
4. Apply exists_primeCompl_mul_eq_of_integer to hv1.le to get a : 𝓞 K and d ∈ q.primeCompl (d ∉ q)
   with (β : K) * d = a. Since both β and d have v-adic valuation 1, so does a, yielding a ∉ q; the
   level-0 congruence a - d ∈ q ^ 0 = ⊤ closes by simp (lines 54–63).

Boundary cases: S may be empty and need not consist solely of maximal ideals (only q with
q.IsMaximal ∧ q ∉ S are tested). For n = 1 the claim is tautological; hn : 0 < n is used only as
n ≠ 0 (line 42) and cannot be dropped, since for K = ℚ and S = ∅, 2 ^ 0 = 1 ∈ sUnitSubgroup ℚ ∅
while 2 ∉ sUnitSubgroup ℚ ∅.

Small-case check: for K = ℚ, S = ∅, n = 2, and β = -1, (-1) ^ 2 = 1 lies in sUnitSubgroup ℚ ∅, and
at every maximal ideal (p) of ℤ, (-1) has p-adic valuation 1 with witness (-1) * 1 = -1 (-1, 1 ∉ (p)).
For K = ℚ, S = {(2)}, n = 2, and β = 1 / 2, β ^ 2 = 1 / 4 is a {(2)}-unit and so is β.

Used directly only by P.M26586 (line 131) to place an n-th root of a ratio of S-units back in the
S-unit subgroup.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem mem_sUnitSubgroup_of_pow_mem (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S) : β ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S := by
  classical
  unfold RayNormReciprocity.NormIndex.sUnitSubgroup at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have hAtQ := h q hq
  obtain ⟨hqm, -⟩ := hq
  have hQNeBot : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, hQNeBot⟩
  have hIdealEqQ : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [RayNormReciprocity.NormIndex.mem_localCongruence_iff] at hAtQ ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := hAtQ
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have hValBetaPowOne : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have hNNeZero : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt hNNeZero
      rw [hValBetaPowOne] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt hNNeZero
      rw [hValBetaPowOne] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, hDenomMulBeta⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have hValDenomOne : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← hDenomMulBeta, map_mul, hv1, hValDenomOne, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, hDenomMulBeta, ?_⟩
  simp

end

end Deduction2.ZetaDivisibility.CoverStatement
