/- Reading edition
P.M78530 · How does a depth-two root certificate give a nonvanishing factor-system polynomial?

This module proves depth_two_factor_aux_of_estimates (w071941, source lines 65–158), establishing
DepthTwoAuxConstruction (w510937, defined in P.M25128). Given 11 modular hypotheses—
MonicPolynomialData.BadPrimeHeightBound (defined in P.M53251), RootApproxCertificate,
RelationIdealVanishes, and FactorSystemEvalCompat (defined in P.M25128), plus
boundedGraphApproximation, frobeniusYFactorReduction, frobeniusGroupPowerReduction,
groupedExponentBounds, factorSplittingProperties, primePowerGroupProperties, and
commonPrimePowerDividesLeading (all defined in P.M04309)—and naturals d, k, r, ν, e, h satisfying
  3 ≤ d,   3 ≤ ν,   (d + ν + 2)⁵ ≤ k,   8 * d * (d + 1) ≤ k,   2 ≤ r,
  (r² + 1) * ((d + ν + 2)³ + e) ≤ k,   and   √(2 * d) * (ν + 1 / 2) + 1 ≤ e,
it derives uniformFactorAuxBound 2 d k r ((d + ν + 2)³) h e ν (defined in P.M77217). Write
K = (d + ν + 2)³ and R = r² + 1. For every SquarefreeHomogeneousForm d F (P.M21204) with
a₀ = evalBinary F 1 0 ≠ 0 (P.M97282), it produces D : ℤ with D ≠ 0 and
  integerLogHeight D ≤ k * (1 + log (binaryCoeffNorm F)),
and then for every coprime x, y > 0 with m = F(x, y) ≠ 0, prime p > k not dividing x * y * m * D,
reals lam, s, M ≥ 0 with M ≤ d * (1 + s), and τ : FactorSystemVar R → ℝ with τ ≥ 0,
τ (inl 0), τ (inl 1) ≤ (1 + s) * lam, and τ (inl 2) ≤ M * lam, it constructs a polynomial P over
K_p = PrimeCoordinates.PrimeFieldClosure p at uniform Witt depth 2 lying in
  null p K_p 2 k (wittFactorRelations p 2 R F) τ (rothVanishingThresholds γ₀ γ₁) U 2
with ev at integerWittPoint p K_p (factorSystemPoint r F x y) nonzero, where
  γ₀ = lam * ((1 + s) * (K + e) - (ν - 1) * ((1 + s) * d - M)),   γ₁ = lam * (4 * h * (1 + s)),
and (writing Frob for wittFrobeniusSubstitution)
  U j f = Frob (map (Int.castRingHom K_p) (factorConstraintPolynomials R j f)) ^
    factorConstraintExponents R (2 - 1) K (3 * h) ν j f.
Here integerLogHeight, relationSpace, and null are defined in P.M56484; weightAtMost,
weightAtLeast, and exactWeight in P.M36453; wittFrobeniusSubstitution in P.M58801;
rothVanishingThresholds in P.M10391; binaryDepth, binaryFormWittEval, and weightIdeal2 in P.M58536;
and the factor-system objects in P.M77217 and P.M04309.

Private helpers (lines 13–63) supply monotonicity of relationSpace in k (relation_space_mono_of_le,
w867012, lines 13–17), monotonicity of weightAtMost in its bound (weightAtMost_mono7, w135669,
lines 19–21), submodule-product monotonicity (mem_submodule_mul_of_le3, w398150, lines 23–26),
1 ≤ binaryCoeffNorm F for any F ≠ 0 (one_le_binaryPolyCoeffL1Norm_of_ne_zero, w981920,
lines 57–63), and eval_factorRelations_eq_zero (w166259, lines 28–55). The last verifies that every
relation factorRelations F R j vanishes at factorSystemPoint r F x y when F.IsHomogeneous d, 2 ≤ r,
0 < y, IsCoprime x y, m ≠ 0, and a₀ ≠ 0:
- inl 0 (lines 34–40): X (inl 2) - rename (binaryVarEmbedding R) F gives m - m = 0.
- inl 1 (lines 41–46): X (inl 1) - X (inl 3) * X (inl 4) vanishes by factorSplittingProperties.1
  (fed commonPrimePowerDividesLeading) and (y.natAbs : ℤ) = y from 0 ≤ y.
- inr j (lines 47–55): X (inl 2) - X (inr (j, 0)) ^ j * X (inr (j, 1)) vanishes by
  primePowerGroupProperties.1 j and Int.mul_ediv_cancel'.

Main proof (lines 65–158):
1. Discriminant bound (lines 67–84). Packages F as Data2 1 1 d F (defined in P.M97282, using
   Roth2.wt 1 1 = 1, 1 + 1 < d, and Or.inl ⟨rfl, rfl⟩). BadPrimeHeightBound yields D ≠ 0 with
   integerLogHeight D ≤ 8 * d * (log (max 1 ‖F‖₁) + d) and HasGoodReduction3 p 1 1 F (P.M72417) for
   primes p with ¬ p ∣ D and d < p. From a₀ ≠ 0 comes F ≠ 0, so 1 ≤ ‖F‖₁, log ‖F‖₁ ≥ 0, and
   8 * d * (log ‖F‖₁ + d) ≤ 8 * d * (d + 1) * (1 + log ‖F‖₁) ≤ k * (1 + log ‖F‖₁).
2. Depth-two certificate (lines 85–100). From k < p and the parameter inequalities come K + e ≤ k,
   (d + ν + 2)⁵ < p, d < p, ¬ (p : ℤ) ∣ D, and ¬ (p : ℤ) ∣ x * y * m. RootApproxCertificate gives
   (E, B) with E ≤ K + √(2 * d) * (ν + 1 / 2) + 1 ≤ K + e, B ∈ weightAtMost 1 (E - K),
   A = Frob(X 1)^K * B ∈ exactWeight 1 E ∩ weightIdeal2 p K_p (binaryDepth 2) 2
   (binaryFormWittEval p 2 F) ν, and ev A ≠ 0 at ![x, y].
3. Bounded graph approximation (lines 101–113). boundedGraphApproximation at depth 2, cap K + e,
   order ν, and radius R yields P with 1-weight ≤ K + e ≤ k, τ-weight ≤ γ₀ (relaxing E ≤ K + e via
   lam ≥ 0 and s ≥ 0), and valueSlotWeight-weight ≥ ν - 1, such that
   renameBinaryToFactorSystem A - P ∈ relationSpace (K + e) * weightAtMost 1 (K + e), which widens
   to relationSpace k * weightAtMost 1 k by monotonicity.
4. Leading-cofactor constraint inl 0 (lines 114–129). Since E - K ≤ k - K, reindexing via
   SevenSlotEmbedding.rename_mem_weightedSubmodule (proved in P.M81211) puts rename B in
   weightAtMost 1 (k - K). frobeniusYFactorReduction applies to Frob(X (inl 1))^K * rename B;
   rewriting by rename_frobenius_pow_mul (proved in P.M45959) to rename A and subtracting
   rename A - P puts P in (span {Frob(X (inl 3))^K} ⊔ relationSpace k) * weightAtMost 1 k.
5. Prime-power group constraints inr j (lines 130–142). For 3 ≤ ν, ((ν - 2 : ℕ) : ℝ) + 1 = ν - 1;
   for j : Fin R, j < R and R * (K + e) ≤ k give (j + 1) * (K + e) ≤ k. Thus
   frobeniusGroupPowerReduction applies with g = ν - 2, yielding exponent (j - (2 - 1)) * (ν - 2).
6. Nonvanishing and assembly into null ... 2 (lines 143–158). eval_factorRelations_eq_zero and
   RelationIdealVanishes give ev (rename A - P) = 0 at factorSystemPoint r F x y, so
   FactorSystemEvalCompat gives ev P = ev A ≠ 0. Because P already sits in stage 1 of null
   (over null ... 0 = ⊥, using γ₀), Submodule.mem_sup_left embeds it into null ... 2. The inl 1
   constraint is trivial because factorConstraintExponents R 1 K (3 * h) ν 0 (inl 1) = 0, so
   U 0 (inl 1) = 1.

Edge cases. Because P enters null ... 2 through its first summand null ... 1, neither γ₁ nor the
j = 1 constraints are used, so h is unconstrained (h = 0 is allowed here, even though
factorParameterConditions in P.M77217 requires 1 ≤ h). Similarly hx : 0 < x is unused in the body
(eval_factorRelations_eq_zero needs only 0 < y to drop natAbs; x ≠ 0 follows from ¬ p ∣ x * y * m).
The lower bound 1 ≤ ‖F‖₁ is essential in step 1 so that max 1 ‖F‖₁ = ‖F‖₁ and log ‖F‖₁ ≥ 0. Note
k < p and (d + ν + 2)⁵ < p are strict while all parameter bounds on k, d, ν, r, e are non-strict.

Sanity check. At minimal parameters d = 3, ν = 3, r = 2, h = 0: √6 * (7 / 2) + 1 ≈ 9.573 gives
minimal e = 10; K = 512, (d + ν + 2)⁵ = 32768, 8 * d * (d + 1) = 96, and 5 * (512 + 10) = 2610, so
k = 32768 satisfies every hypothesis and ν - 2 = 1. For eval_factorRelations_eq_zero at r = 2
(R = 5), F(X, Y) = 6X³ + Y³ (a₀ = 6), (x, y) = (1, 12), m = 1734 = 2 * 3 * 17²: v₂(12) = 2 > v₂(6)
and v₃(12) = 1 ≤ v₃(6) give leadingDivisorOfY = 3 and leadingCofactorOfY = 4 (4 * 3 = 12), with
coprimePartOfValue = 867 = 3 * 17²; the groups for j = 0, 1, 2, 3, 4 are 1, 3, 17, 1, 1, checking
3¹ * 578 = 1734 and 17² * 6 = 1734.

Callers. Only P.M24323 (MainBoundsAssembly) imports this module. Its theorem
depth_two_factor_aux_exists passes depth_two_factor_aux_of_estimates to
depth_two_factor_aux_of_components (proved in P.M25128), supplying the 11 hypotheses from P.M98945
(with P.M32204), P.M24323 (root_approx_certificate_holds, via P.M02504), P.M04727, P.M49727,
P.M04607 (with P.M39392), P.M13869, P.M32421, P.M28862, P.M22917, P.M96778, and P.M21151.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents
public import P.Roth.F.FrobeniusYFactorRelationMembership
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem relation_space_mono_of_le {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  unfold relationSpace
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem weightAtMost_mono7 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem mem_submodule_mul_of_le3 {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem eval_factorRelations_eq_zero (hMin : commonPrimePowerDividesLeading) (hSplitting4 : factorSplittingProperties) (hGroupedExp : groupedExponentBounds) (hPrimePowerGroup : primePowerGroupProperties)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalBinary F x y ≠ 0) (ha₀ : evalBinary F 1 0 ≠ 0) (j : FactorRelationIdx (r ^ 2 + 1)) :
    eval (factorSystemPoint r F x y) (factorRelations F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - rename (binaryVarEmbedding (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : factorSystemPoint r F x y ∘ binaryVarEmbedding (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (evalBinary F x y)
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (hSplitting4 (evalBinary F 1 0) y (evalBinary F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y) : ℤ) * (leadingDivisorOfY (evalBinary F 1 0) y (evalBinary F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (hPrimePowerGroup hGroupedExp r (evalBinary F 1 0) y (evalBinary F x y) hr hm).1 j
    have hd' : ((primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ)) ∣ evalBinary F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show evalBinary F x y - (primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ) *
      (evalBinary F x y / (primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem one_le_binaryPolyCoeffL1Norm_of_ne_zero {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ binaryCoeffNorm F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem depth_two_factor_aux_of_estimates : DepthTwoAuxConstruction := by
  intro hBadPrime hRootCert hS hY hE hRelVanishes hFactorEvalCompat hGroupedExp hSplitting4 hPrimePowerGroup hMin d k r ν e h hd hν h5 hEightDegLeK hr hRBound he F hF ha₀
  have hW : Roth2.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have hDataTwo : Data2 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, hDBound, hGoodRed⟩ := hBadPrime 1 1 d F hDataTwo
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [evalBinary])
    have hFOneLe := one_le_binaryPolyCoeffL1Norm_of_ne_zero hF0
    have hLogFNormNonneg : 0 ≤ Real.log (binaryCoeffNorm F) := Real.log_nonneg hFOneLe
    rw [max_eq_right hFOneLe] at hDBound
    have hKBound : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hEightDegLeK
    push_cast at hKBound
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine hDBound.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hKBound (by linarith : (0 : ℝ) ≤ 1 + Real.log (binaryCoeffNorm F)), mul_nonneg hdNonneg hLogFNormNonneg,
      mul_nonneg (mul_nonneg hdNonneg hdNonneg) hLogFNormNonneg]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ hLam hs hM hMBound hτ hTauZeroLe hτ1 hτ2
  have hSumLeK : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hRBound
  have hCubeLeK : (d + ν + 2) ^ 3 ≤ k := by omega
  have hCastBound : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast hSumLeK
  have hFifth : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have hDeg : d < p := by nlinarith
  have hpNotDvdD : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have hpNotDvd : ¬ (p : ℤ) ∣ x * y * evalBinary F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, hEUpperBound, hB, hAExactWeight, hAWeightIdeal, hEvalA⟩ :=
    hRootCert p d ν F x y hF (by omega) (by omega) hFifth (hGoodRed p hpf hpNotDvdD hDeg) hpNotDvd
  have hELe : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have hECast : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at hELe ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 hAExactWeight
    hECast hAWeightIdeal hLam hs hM hMBound hτ hTauZeroLe hτ1 hτ2
  obtain ⟨hP', hPValSlotGe⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hPWeightTauE⟩ := Submodule.mem_inf.1 hP'
  have hPWeightK : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := weightAtMost_mono7 hCastBound hP1
  have hPWeightTau : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    weightAtMost_mono7 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hELe (by linarith)) _) hLam) hPWeightTauE
  have hDiffMem : renameBinaryToFactorSystem p 2 (r ^ 2 + 1) (wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k (wittFactorRelations p 2 (r ^ 2 + 1) F) *
        weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
    mem_submodule_mul_of_le3 (relation_space_mono_of_le _ hSumLeK) (weightAtMost_mono7 hCastBound) hR
  have hBWeight : renameBinaryToFactorSystem p 2 (r ^ 2 + 1) B ∈
      weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hCubeLeK]
      push_cast at hELe hCastBound ⊢
      linarith
    exact SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := binaryVarEmbedding (r ^ 2 + 1)) (fun _ => rfl) (weightAtMost_mono7 hle hB)
  have hPSpan : P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (FactorSystemVar (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k (wittFactorRelations p 2 (r ^ 2 + 1) F)) *
          weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) hCubeLeK hBWeight
    rw [← rename_frobenius_pow_mul (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (mem_submodule_mul_of_le3 le_sup_right le_rfl hDiffMem)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hPInfWeight : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      weightAtLeast p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) (valueSlotWeight (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hPValSlotGe⟩
  have hGroupWeightLeK : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) hRBound
    exact_mod_cast this
  have hrel := eval_factorRelations_eq_zero hMin hSplitting4 hGroupedExp hPrimePowerGroup hF.1 hr hy hxy hm ha₀
  have hz := hRelVanishes p 2 k (r ^ 2 + 1) F (factorSystemPoint r F x y) _ (by norm_num) hrel hDiffMem
  rw [map_sub, hFactorEvalCompat p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ hEvalA⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPWeightK, hPWeightTau⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact mem_submodule_mul_of_le3 le_sup_left le_rfl hPSpan
  · have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p)
        (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          factorConstraintExponents (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar (r ^ 2 + 1) => 2)) hPWeightK
    rw [one_mul] at h1
    simp only [hU]
    exact mem_submodule_mul_of_le3 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mem_submodule_mul_of_le3 le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (hGroupWeightLeK j) hPInfWeight)

end ArithmeticCore.Roth2
