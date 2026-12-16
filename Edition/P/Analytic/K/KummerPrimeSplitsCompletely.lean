/- Reading edition
P.M93354 · When does local congruence force a prime p to split completely in a Kummer extension?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement, v648205.w538264.w107924,
source line 9), let `L/K` be a Galois extension of number fields (`K, L : Type`, line 15),
`n : ℕ` with `hn : 0 < n`, `hζ : IsPrimitiveRoot ζ n` (`ζ : K`), and `w : Kˣ` with
`h : IsKummerGenerated K n L {w}` (w777038, P.M63431, line 7). Given a maximal ideal `p` of `𝓞 K`
and `k : ℕ` satisfying the strict Hensel bound `hk : 2 * v_p(n) < k` — where `v_p(n)` is
`primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p` (v490912, P.M51919, line 5) — and
`hw : w ∈ nthPowerSubgroup K n ⊔ localCongruenceSubgroup K p k` (w223195, w186004), the main
theorem `unramified_frobenius_eq_one_of_local_power` (w875656, source lines 238–258) proves
  ¬ isRamifiedPrime K L p ∧ arithmeticFrobeniusOrOne K L p = 1   (w988379, v254319, P.M96595).

It rests on the private lemma `stabilizer_eq_one_of_local_power` (w582424, source lines 20–236):
for any maximal ideal `Q` of `𝓞 L` with `Q.under (𝓞 K) = p` and any `σ : Gal(L/K)` with
`σ • Q = Q`, we have `σ = 1`. Write `|·|_Q` for `extensionPrime.intValuation` at `Q`.

1. Reducing `σ = 1` to `ζ ^ c = 1` (lines 26–51): set `n = n' + 1` (line 26). Unpack `hw` as
   `w = x ^ (n' + 1) * z` with `x ∈ Kˣ` (lines 29–30, 53–54) and `mem_localCongruence_iff p k z`
   (w306059, P.M45720, line 6) as `g₁, g₂ ∈ 𝓞 K \ p` with `(z : K) * (g₂ : K) = (g₁ : K)` and
   `g₁ - g₂ ∈ p ^ k` (line 31). Pick `α : L` with `α ^ (n' + 1) = algebraMap K L w` (line 32;
   `α ≠ 0` at lines 35–38). Since `(σ α / α) ^ (n' + 1) = 1`, `σ α = algebraMap K L ζ ^ c * α` for
   some `c : ℕ` (lines 39–42). If `algebraMap K L ζ ^ c = 1`, then `σ` fixes `α` and hence every
   other `(n' + 1)`-th root `α' = ζ ^ j * α`, so `h.2` gives `σ = 1` (lines 43–51).
2. Integral `Q`-units and closest conjugate `γ` (lines 52–106): `((g₂ : K) / x) * α` has
   `(n' + 1)`-th power `algebraMap K L (g₂ ^ n' * g₁)` (lines 55–62), so it is integral over `ℤ`
   (lines 63–66). Define `B, Z, G ∈ 𝓞 L` lifting `((g₂ : K) / x) * α`, `algebraMap K L ζ`, and
   `g₂` (lines 67–69), so `Z` is a primitive `(n' + 1)`-th root of unity (lines 70–71) and
   `B ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * g₁)` (lines 72–74). Form `HeightOneSpectrum`
   primes `basePrime` (`p`) and `extensionPrime` (`Q`) (lines 75–79); `g₁, g₂ ∉ p` and
   `Z ^ (n' + 1) = 1` give `|G|_Q = |Z|_Q = |B|_Q = 1` (lines 80–97). Pick `j₀ ∈ Finset.range n`
   minimizing `|B - Z ^ j * G|_Q` (lines 98–99); periodicity of `Z` extends minimality to all
   `j : ℕ` (lines 100–105). Set `γ := B - Z ^ j₀ * G` (line 106).
3. Strict Hensel bound `|γ|_Q < |n' + 1|_Q` (lines 107–173): factor
   `B ^ (n' + 1) - G ^ (n' + 1) = (∏_{i < n'} (B - Z ^ (i + 1) * (Z ^ j₀ * G))) * γ` via
   `X_pow_sub_C_eq_prod` (lines 107–113). From `(1 - Z ^ (i + 1)) * (Z ^ j₀ * G) =`
   `(B - Z ^ (i + 1 + j₀) * G) - γ`, ultrametricity, `|Z|_Q = |G|_Q = 1`, and minimality of
   `|γ|_Q` yield `|1 - Z ^ (i + 1)|_Q ≤ |B - Z ^ (i + 1) * (Z ^ j₀ * G)|_Q` (lines 114–124).
   Multiplying over `i < n'` and applying `prod_one_sub_pow_eq_order` (lines 125–126) gives
   `|n' + 1|_Q ≤ ∏_{i < n'} |B - Z ^ (i + 1) * (Z ^ j₀ * G)|_Q` (lines 128–130). Meanwhile,
   `B ^ (n' + 1) - G ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * (g₁ - g₂))` (lines 133–134).
   With ramification index `e ≠ 0` of `Q/p` (lines 137–138, 152) and `v = v_p(n' + 1)` (line 153),
   `intValuation_liesOver` and `2 * v < k` give `|B ^ (n' + 1) - G ^ (n' + 1)|_Q ≤ exp(−k) ^ e <`
   `(exp(−v) ^ e) ^ 2 ≤ |n' + 1|_Q ^ 2` (lines 139–164). Hence `|γ|_Q < |n' + 1|_Q` (lines 165–173).
4. Stabilizer forces `Z ^ c = 1` (lines 174–236): with `m := multiplicity Q (span {n' + 1})`
   (line 174), `|t|_Q < |n' + 1|_Q ↔ t ∈ Q ^ (m + 1)` (lines 175–193). Since `σ • Q = Q`,
   `σ • γ ∈ Q ^ (m + 1)` (lines 194–196). Since `σ • B = Z ^ c * B`, `σ • G = G`, `σ • Z = Z`
   (lines 197–211), `(Z ^ c - 1) * B = σ • γ - γ` (lines 212–214), so `|B|_Q = 1` gives
   `|Z ^ c - 1|_Q < |n' + 1|_Q` (lines 215–219). If `Z ^ c ≠ 1`, then `r := c % (n' + 1)` satisfies
   `1 ≤ r ≤ n'` (lines 220–226), so `1 - Z ^ r` divides `n' + 1` in `𝓞 L` (lines 227–228) and
   `|n' + 1|_Q ≤ |Z ^ c - 1|_Q` (lines 229–232), contradiction (line 233).
5. Conclusion (lines 238–258): `Ideal.inertia_le_stabilizer Q` shows every inertia element above
   `p` equals `1`, giving `¬ isRamifiedPrime K L p` (lines 247–252). Unfolding
   `arithmeticFrobeniusOrOne` (line 253), any chosen arithmetic Frobenius lies in its prime's
   stabilizer (`IsArithFrobAt.mem_stabilizer`), hence equals `1`; the empty branch is `1` by
   definition (lines 254–258).

Small-case check and boundaries: for `K = ℚ`, `n = 2`, `ζ = −1`, at `p = (5)` we have `v_5(2) = 0`,
so `k = 1` suffices; `w = −1 = 2 ^ 2 * (−1 / 4)` satisfies `−1 − 4 = −5 ∈ (5)` and `(5)` splits in
`ℚ(i)`. At `p = (2)`, `v_2(2) = 1`, so `hk` requires `k ≥ 3`: `w = 17` (`17 − 1 = 16 ∈ (2) ^ 4`)
splits `(2)` in `ℚ(√17)`, whereas `k = 2` is not enough (`w = 5 ≡ 1 (mod 4)` makes `(2)` inert in
`ℚ(√5)`). Likewise `k = 0` fails at `p = (5)` (`w = 2` makes `(5)` inert in `ℚ(√2)`). For `n = 1`
(`n' = 0`), the product over `Finset.range 0` is `1` and `Z = 1`, so everything closes trivially.

Imported only by P.M70874 (LocalPowerSUnitsAreGlobalPowers).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.L.LocalCongruenceAndPositivity
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Pointwise
open IsDedekindDomain Polynomial

private lemma stabilizer_eq_one_of_local_power {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : IsKummerGenerated K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) (hQp : Q.under (𝓞 K) = p)
    (σ : Gal(L/K)) (hσ : σ • Q = Q) : σ = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := hp.isPrime
  have := hQ.isPrime
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨g₁, g₂, hg₁, hg₂, hLocalFracEq, hgk⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff p k z).mp hz
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have hMappedZetaPrimitive : IsPrimitiveRoot (algebraMap K L ζ) (n' + 1) :=
    hζ.map_of_injective (algebraMap K L).injective
  have hw0 : (w : K) ≠ 0 := w.ne_zero
  have hAlphaPowNeZero : α ^ (n' + 1) ≠ 0 := by
    rw [hα]; exact (_root_.map_ne_zero _).mpr hw0
  have hα0 : α ≠ 0 := fun h0 => hAlphaPowNeZero (by rw [h0, zero_pow (Nat.succ_ne_zero n')])
  have hRatioPowOne : (σ α / α) ^ (n' + 1) = 1 := by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, ← hα, div_self hAlphaPowNeZero]
  obtain ⟨c, -, hc⟩ := hMappedZetaPrimitive.eq_pow_of_pow_eq_one hRatioPowOne
  have hSigmaAlpha : σ α = algebraMap K L ζ ^ c * α := by rw [hc, div_mul_cancel₀ _ hα0]
  suffices hc1 : algebraMap K L ζ ^ c = 1 by
    apply h.2 σ
    rintro α' ⟨u, hu, hα'⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have h' : (α' / α) ^ (n' + 1) = 1 := by rw [div_pow, hα', ← hα, div_self hAlphaPowNeZero]
    obtain ⟨j, -, hj⟩ := hMappedZetaPrimitive.eq_pow_of_pow_eq_one h'
    have hAlphaPrimeEq : α' = algebraMap K L ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [hAlphaPrimeEq, map_mul, map_pow, hSigmaAlpha, hc1, one_mul, AlgEquiv.commutes]
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  have hwx : (w : K) = (x : K) ^ (n' + 1) * z := by
    rw [← hyz, Units.val_mul, powMonoidHom_apply, Units.val_pow_eq_pow_val]
  have hScaledAlphaPow : (algebraMap K L ((g₂ : K) / x) * α) ^ (n' + 1) =
      algebraMap K L (((g₂ ^ n' * g₁ : 𝓞 K)) : K) := by
    rw [mul_pow, hα, ← map_pow, ← map_mul, hwx]
    congr 1
    have e : ((g₂ ^ n' * g₁ : 𝓞 K) : K) = (g₂ : K) ^ n' * (g₁ : K) := by
      push_cast; ring
    rw [e, ← hLocalFracEq, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
    ring
  have hint : IsIntegral ℤ (algebraMap K L ((g₂ : K) / x) * α) := by
    refine IsIntegral.of_pow (Nat.succ_pos n') ?_
    rw [hScaledAlphaPow]
    exact IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe _)
  let B : 𝓞 L := ⟨_, hint⟩
  let Z : 𝓞 L := ⟨_, hMappedZetaPrimitive.isIntegral (Nat.succ_pos n')⟩
  let G : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) g₂
  have hZPrimitive : IsPrimitiveRoot Z (n' + 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) hMappedZetaPrimitive RingOfIntegers.coe_injective
  have hBPow : B ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * g₁) := by
    apply RingOfIntegers.ext
    exact (map_pow (algebraMap (𝓞 L) L) B (n' + 1)).trans (hScaledAlphaPow.trans rfl)
  have hpne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have hQNeBot : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  let basePrime : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpne⟩
  let extensionPrime : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ.isPrime, hQNeBot⟩
  have hLiesOver : extensionPrime.asIdeal.LiesOver basePrime.asIdeal := ⟨hQp.symm⟩
  have hV1 : ∀ t : 𝓞 L, t ∉ Q → extensionPrime.intValuation t = 1 :=
    fun t ht => (extensionPrime.intValuation_eq_one_iff_mem_primeCompl t).mpr ht
  have hMapMemImpMem : ∀ t : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) t ∈ Q → t ∈ p := by
    intro t ht; rw [← hQp]; exact ht
  have hValGOne : extensionPrime.intValuation G = 1 := hV1 G (fun hG => hg₂ (hMapMemImpMem _ hG))
  have hValZOne : extensionPrime.intValuation Z = 1 := by
    refine hV1 Z (fun hZMemQ => hQ.ne_top ?_)
    have := Q.pow_mem_of_mem hZMemQ (n' + 1) (Nat.succ_pos _)
    rw [hZPrimitive.pow_eq_one] at this
    exact (Ideal.eq_top_iff_one _).mpr this
  have hValBOne : extensionPrime.intValuation B = 1 := by
    refine hV1 B (fun hBMemQ => ?_)
    have h1 := Q.pow_mem_of_mem hBMemQ (n' + 1) (Nat.succ_pos _)
    rw [hBPow] at h1
    have h2 := hMapMemImpMem _ h1
    rcases hp.isPrime.mem_or_mem h2 with h3 | h3
    · exact hg₂ (hp.isPrime.mem_of_pow_mem _ h3)
    · exact hg₁ h3
  obtain ⟨j₀, -, hMinOnRange⟩ := Finset.exists_min_image (Finset.range (n' + 1))
    (fun j => extensionPrime.intValuation (B - Z ^ j * G)) ⟨0, by simp⟩
  have hValMin : ∀ j : ℕ, extensionPrime.intValuation (B - Z ^ j₀ * G) ≤ extensionPrime.intValuation (B - Z ^ j * G) := by
    intro j
    have hj : Z ^ j = Z ^ (j % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div j (n' + 1), pow_add, pow_mul, hZPrimitive.pow_eq_one, one_pow, mul_one]
    rw [hj]
    exact hMinOnRange _ (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  set γ := B - Z ^ j₀ * G with hγ
  have hPowDiffFactor : B ^ (n' + 1) - G ^ (n' + 1) =
      (∏ i ∈ Finset.range n', (B - Z ^ (i + 1) * (Z ^ j₀ * G))) * γ := by
    have e : (Z ^ j₀ * G) ^ (n' + 1) = G ^ (n' + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm j₀, pow_mul, hZPrimitive.pow_eq_one, one_pow, one_mul]
    have := congrArg (Polynomial.eval B) (X_pow_sub_C_eq_prod hZPrimitive (Nat.succ_pos n') e)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at this
    rw [this, Finset.prod_range_succ', pow_zero, one_mul]
  have hfac : ∀ i, extensionPrime.intValuation (1 - Z ^ (i + 1)) ≤
      extensionPrime.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    intro i
    have e : (1 - Z ^ (i + 1)) * (Z ^ j₀ * G) = (B - Z ^ (i + 1) * (Z ^ j₀ * G)) - γ := by
      rw [hγ]; ring
    have h1 : extensionPrime.intValuation ((1 - Z ^ (i + 1)) * (Z ^ j₀ * G)) = extensionPrime.intValuation (1 - Z ^ (i + 1)) := by
      rw [map_mul, map_mul, map_pow, hValZOne, hValGOne, one_pow, mul_one, mul_one]
    rw [← h1, e]
    refine (Valuation.map_sub _ _ _).trans (max_le le_rfl ?_)
    have := hValMin (i + 1 + j₀)
    rwa [pow_add, mul_assoc] at this
  have hDegreeProd : ((n' + 1 : ℕ) : 𝓞 L) = ∏ i ∈ Finset.range n', (1 - Z ^ (i + 1)) := by
    rw [hZPrimitive.prod_one_sub_pow_eq_order]; push_cast; ring
  have hSuccCastNeZero : ((n' + 1 : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
  have hDegreeValuationLe : extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤
      ∏ i ∈ Finset.range n', extensionPrime.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    rw [hDegreeProd, map_prod]; exact Finset.prod_le_prod (fun i _ => hfac i)
  have hlt : extensionPrime.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) <
      extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) ^ 2 := by
    have hPowDiffMap : B ^ (n' + 1) - G ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * (g₁ - g₂)) := by
      rw [hBPow, ← map_pow, ← map_sub]; congr 1; ring
    have hSuccCastMap : ((n' + 1 : ℕ) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) ((n' + 1 : ℕ) : 𝓞 K) :=
      (map_natCast _ _).symm
    have he0 : basePrime.asIdeal.ramificationIdx' extensionPrime.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver extensionPrime.asIdeal hpne
    have hc : basePrime.intValuation (g₂ ^ n' * (g₁ - g₂)) ≤ WithZero.exp (-(k : ℤ)) :=
      (basePrime.intValuation_le_pow_iff_mem _ k).mpr (Ideal.mul_mem_left _ _ hgk)
    have hExpNegLe : WithZero.exp (-((RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p : ℕ) : ℤ)) ≤
        basePrime.intValuation ((n' + 1 : ℕ) : 𝓞 K) := by
      rw [basePrime.exp_le_intValuation_iff_emultiplicity_le]
      have hSpanSuccNeZero : Ideal.span {((n' + 1 : ℕ) : 𝓞 K)} ≠ 0 := by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors basePrime.irreducible hSpanSuccNeZero,
        normalize_eq]
      exact le_rfl
    rw [hPowDiffMap, hSuccCastMap, ← HeightOneSpectrum.intValuation_liesOver basePrime extensionPrime,
      ← HeightOneSpectrum.intValuation_liesOver basePrime extensionPrime]
    set e := basePrime.asIdeal.ramificationIdx' extensionPrime.asIdeal with he
    set v := RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p with hPrimeMultDef
    calc basePrime.intValuation (g₂ ^ n' * (g₁ - g₂)) ^ e ≤ WithZero.exp (-(k : ℤ)) ^ e :=
          pow_le_pow_left' hc e
      _ < (WithZero.exp (-(v : ℤ)) ^ e) ^ 2 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        have h1 : 2 * v * e < k * e := Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero he0)
        have h2 : ((2 * v * e : ℕ) : ℤ) < ((k * e : ℕ) : ℤ) := by exact_mod_cast h1
        simp only [smul_neg, nsmul_eq_mul]
        push_cast at h2 ⊢
        nlinarith
      _ ≤ (basePrime.intValuation ((n' + 1 : ℕ) : 𝓞 K) ^ e) ^ 2 :=
          pow_le_pow_left' (pow_le_pow_left' hExpNegLe e) 2
  have hValGammaLt : extensionPrime.intValuation γ < extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    by_contra hValGammaNotLt
    rw [not_lt] at hValGammaNotLt
    have e2 : extensionPrime.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) =
        extensionPrime.intValuation γ * ∏ i ∈ Finset.range n', extensionPrime.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
      rw [hPowDiffFactor, map_mul, map_prod, mul_comm]
    have h3 := mul_le_mul' hValGammaNotLt hDegreeValuationLe
    rw [← e2, ← sq] at h3
    exact absurd hlt (not_lt.mpr h3)
  set m := multiplicity Q (Ideal.span {((n' + 1 : ℕ) : 𝓞 L)}) with hm
  have hVn : extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) = WithZero.exp (-(m : ℤ)) :=
    extensionPrime.intValuation_eq_exp_neg_multiplicity hSuccCastNeZero
  have hValuationLtImp : ∀ t : 𝓞 L, extensionPrime.intValuation t < extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) →
      t ∈ Q ^ (m + 1) := by
    intro t ht
    rw [hVn] at ht
    have h1 : ¬ (WithZero.exp (-(m : ℤ)) ≤ extensionPrime.intValuation t) := not_le.mpr ht
    rw [extensionPrime.exp_le_intValuation_iff_emultiplicity_le] at h1
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ emultiplicity extensionPrime.asIdeal (Ideal.span {t}) := by
      push_cast; exact Order.add_one_le_of_lt (not_le.mp h1)
    exact (extensionPrime.intValuation_le_pow_iff_mem t (m + 1)).mp
      ((extensionPrime.intValuation_le_exp_iff_le_emultiplicity).mpr h2)
  have hIdealPowValuationLt : ∀ t : 𝓞 L, t ∈ Q ^ (m + 1) →
      extensionPrime.intValuation t < extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    intro t ht
    have := (extensionPrime.intValuation_le_pow_iff_mem t (m + 1)).mpr ht
    rw [hVn]
    refine lt_of_le_of_lt this ?_
    rw [WithZero.exp_lt_exp]; push_cast; omega
  have hSigmaGammaMem : σ • γ ∈ Q ^ (m + 1) := by
    have := Ideal.smul_mem_pointwise_smul σ γ _ (hValuationLtImp γ hValGammaLt)
    rwa [smul_pow', hσ] at this
  have hSigmaB : σ • B = Z ^ c * B := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ((g₂ : K) / x) * α) = algebraMap (𝓞 L) L (Z ^ c * B)
    rw [map_mul (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L)]
    change σ (algebraMap K L ((g₂ : K) / x) * α) =
      (algebraMap K L ζ) ^ c * (algebraMap K L ((g₂ : K) / x) * α)
    rw [map_mul, AlgEquiv.commutes, hSigmaAlpha]; ring
  have hSigmaG : σ • G = G := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L (g₂ : K)) = algebraMap K L (g₂ : K)
    exact AlgEquiv.commutes _ _
  have hSigmaZ : σ • Z = Z := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ζ) = algebraMap K L ζ
    exact AlgEquiv.commutes _ _
  have hSmulGamma : σ • γ = Z ^ c * B - Z ^ j₀ * G := by
    rw [hγ, smul_sub, smul_mul', smul_pow', hSigmaB, hSigmaZ, hSigmaG]
  have hdiff : (Z ^ c - 1) * B = σ • γ - γ := by rw [hSmulGamma, hγ]; ring
  have hVc : extensionPrime.intValuation (Z ^ c - 1) < extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    have h1 : extensionPrime.intValuation ((Z ^ c - 1) * B) = extensionPrime.intValuation (Z ^ c - 1) := by
      rw [map_mul, hValBOne, mul_one]
    rw [← h1, hdiff]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hIdealPowValuationLt _ hSigmaGammaMem) hValGammaLt)
  have hZc : Z ^ c = 1 := by
    by_contra hZPowNeOne
    have hr : Z ^ c = Z ^ (c % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div c (n' + 1), pow_add, pow_mul, hZPrimitive.pow_eq_one, one_pow, mul_one]
    have hr0 : c % (n' + 1) ≠ 0 := fun h0 => hZPowNeOne (by rw [hr, h0, pow_zero])
    obtain ⟨s, hs⟩ : ∃ s, c % (n' + 1) = s + 1 := ⟨c % (n' + 1) - 1, by omega⟩
    have hs' : s < n' := by have := Nat.mod_lt c (by omega : 0 < n' + 1); omega
    have hdvd : (1 - Z ^ (s + 1)) ∣ ((n' + 1 : ℕ) : 𝓞 L) := by
      rw [hDegreeProd]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hs')
    obtain ⟨y', hy'⟩ := hdvd
    have h1 : extensionPrime.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤ extensionPrime.intValuation (Z ^ c - 1) := by
      rw [hy', map_mul, hr, hs, ← Valuation.map_neg, neg_sub]
      exact mul_le_of_le_one_right' (extensionPrime.intValuation_le_one y')
    exact absurd hVc (not_lt.mpr h1)
  have := congrArg (algebraMap (𝓞 L) L) hZc
  rw [map_pow, map_one] at this
  exact this

theorem unramified_frobenius_eq_one_of_local_power {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : IsKummerGenerated K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k) :
    ¬ RayNormReciprocity.isRamifiedPrime K L p ∧ RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1 := by
  have key : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∀ σ : Gal(L/K), σ • Q = Q → σ = 1 :=
    fun Q hQ hQp σ hσ => stabilizer_eq_one_of_local_power hn hζ h p hp k hk hw Q hQ hQp σ hσ
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hQp, hInertiaNeBot⟩
    apply hInertiaNeBot
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    exact key Q hQ hQp σ (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q hσ))
  · unfold RayNormReciprocity.arithmeticFrobeniusOrOne
    split_ifs with hex
    · obtain ⟨Q, hQ, hQp, hfr⟩ := hex.choose_spec
      have := hQ.isPrime
      exact key Q hQ hQp _ (MulAction.mem_stabilizer_iff.mp hfr.mem_stabilizer)
    · rfl

end

end Deduction2.ZetaDivisibility.CoverStatement
