/- Reading edition
P.M93580 · How do balanced truncated-radical bounds extend to all squarefree binary forms?

Let F ∈ ℤ[X, Y] be homogeneous of degree d and squarefree over ℚ (SquarefreeHomogeneousForm d F,
defined in P.M21204), with coefficient ℓ¹ norm ‖F‖₁ = binaryCoeffNorm F = Σ |F.coeff m| and
evaluation evalBinary F x y = F(x, y) (both defined in P.M97282). For x, y ∈ ℤ, write
pairHeight x y = max |x| |y| (defined in P.M21204).

TruncatedRadicalBound n d κ β C F (defined in P.M65598, together with truncatedLogCounting) says
that for every coprime pair (x, y) with F(x, y) ≠ 0 and C * (1 + log ‖F‖₁) ≤ log (max |x| |y|),
  ((d : ℝ) - κ - 2 * β) * log (max |x| |y|) < truncatedLogCounting (n - 1) (F(x, y)).
Its restricted version balancedTruncatedCountBound n d κ β C F (defined in P.M77217) keeps the same
threshold and strict conclusion with min x y in place of max |x| |y|, requires 0 < x, 0 < y,
x ≤ (d + 2) * y, and y ≤ (d + 2) * x, and is assumed only for forms with F(1, 0) ≠ 0.

The helper one_le_coeffNorm_of_squarefree (w443295, source lines 11–22) shows 1 ≤ ‖F‖₁ for every
SquarefreeHomogeneousForm d F: squarefreeness over ℚ forces F ≠ 0 (since map 0 = 0 is not
squarefree), picking a nonzero integer coefficient F.coeff m with |F.coeff m| ≥ 1 inside the sum.

The main theorem balanced_to_general_truncated_count (w288308, source lines 24–84) proves
balancedToGeneralTruncatedCount (w584951, defined in P.M77217): for all n, d, C ∈ ℕ and κ, β ∈ ℝ
with 3 ≤ d, a uniform balancedTruncatedCountBound at threshold C yields TruncatedRadicalBound at
threshold fullRangeConstant C d = (C + 1) * (d + 2)² (defined in P.M10391) for all such F.

1. Normalize the point (line 26). exists_normalized_coprime_form_eval (proved in P.M35341) gives a
   SquarefreeHomogeneousForm d G and integers u, v with ‖G‖₁ ≤ ‖F‖₁, 0 ≤ u ≤ v = max |x| |y|,
   IsCoprime u v, and G(u, v) = F(x, y).
2. Shear to make the leading coefficient nonzero (lines 27–31). exists_neg_nat_eval_ne_zero (proved
   in P.M34166) picks j ∈ ℕ with 1 ≤ j ≤ d + 1 and G(-j, 1) ≠ 0. Set
     F' = linearChange (-j) 1 1 0 G,   so   F'(X, Y) = G(-j * X + Y, X),
   with linearChange defined in P.M56132. Its determinant is (-j) * 0 - 1 * 1 = -1, so P.M71457
   (squarefree_form_linear_change_of_det_unit and eval_linear_change) preserves
   SquarefreeHomogeneousForm d F' and gives F'(1, 0) = G(-j, 1) ≠ 0.
3. Verify balance, positivity, coprimality, and value (lines 32–52). Since |x|, |y| ≤ v and
   IsCoprime x y excludes x = y = 0, we have 0 < v. From 0 ≤ u ≤ v and 1 ≤ j ≤ d + 1 come
   v ≤ u + j * v ≤ (d + 2) * v (and hence 0 < u + j * v). A Bézout relation a * u + b * v = 1
   yields (b - a * j) * v + a * (u + j * v) = 1, giving IsCoprime v (u + j * v). Evaluating via
   eval_linear_change gives F'(v, u + j * v) = G(u, v) = F(x, y) ≠ 0.
4. Bound the transformed coefficient norm (lines 53–66). one_le_coeffNorm_of_squarefree yields
   1 ≤ ‖F‖₁ and 0 < ‖F'‖₁. Because max (|-j| + |1|) (|1| + |0|) = j + 1 ≤ d + 2, P.M71457
   (padded_tensor_linear_change_le) gives ‖F'‖₁ ≤ (d + 2)^d * ‖G‖₁ ≤ (d + 2)^d * ‖F‖₁.
5. Transfer the threshold and invoke the balanced bound (lines 67–84). We have pairHeight x y = v
   and min (v : ℝ) (u + j * v) = v. mul_one_add_log_le_of_growth_bound (proved in P.M35341) turns
   (C + 1) * (d + 2)² * (1 + log ‖F‖₁) ≤ log v into C * (1 + log ‖F'‖₁) ≤ log v. Applying the
   balanced hypothesis to F' at (v, u + j * v) (using v ≤ (d + 2) * (u + j * v) as well) and
   rewriting by the min and value equalities yields the strict TruncatedRadicalBound inequality.

Edge cases. one_le_coeffNorm_of_squarefree requires no lower bound on d (at d = 0, F = C c with
c ≠ 0 gives ‖F‖₁ = |c| ≥ 1). In balanced_to_general_truncated_count, the hypothesis 3 ≤ d is bound
to _ and unused in the proof body (line 25), and n, κ, β carry no sign restrictions here. Zero or
negative coordinates in (x, y) are allowed (only (0, 0) is ruled out by coprimality, so v ≥ 1 and
log v ≥ 0; if u = 0 then u + j * v = j * v ≥ v > 0). The threshold uses ≤ while the conclusion uses
strict <; at C = 0, d = 3, fullRangeConstant 0 3 = 25 demands 25 * (1 + log ‖F‖₁) ≤ log v even
though the balanced side only asks 0 ≤ log v.

Sanity check. Take F(X, Y) = X * Y * (X + Y) = X²Y + XY² (d = 3, squarefree over ℚ, F(1, 0) = 0,
‖F‖₁ = 2) at coprime (x, y) = (-3, 5) (pairHeight = 5, F(-3, 5) = -30). Step 1 gives
G(X, Y) = X²Y - XY² and (u, v) = (3, 5). Step 2 picks j = 1 since G(-1, 1) = 2 ≠ 0, giving
F'(X, Y) = 2X³ - 3X²Y + XY² (F'(1, 0) = 2). At (5, 8): gcd(5, 8) = 1, 5 ≤ 8 ≤ 25 = (3 + 2) * 5,
min(5, 8) = 5, F'(5, 8) = 250 - 600 + 320 = -30, and ‖F'‖₁ = 6 ≤ 5³ * 2 = 250. For C = 1,
fullRangeConstant 1 3 = 50 and 1 * (1 + log 250) ≤ 50 * (1 + log 2).

Callers. P.M35341 proves the parallel full-value analogue balanced_to_general_binary_growth_holds.
one_le_coeffNorm_of_squarefree is only used internally (lines 53, 55).
balanced_to_general_truncated_count is imported directly by P.M24323 (MainBoundsAssembly), feeding
main_bounds_of_reductions, explicit_simple_bounds_of_reductions,
computable_simple_bounds_of_reductions, and kappa_two_bounds_of_reductions (proved in P.M41319),
and is also used via P.M24323 in P.M86714 (DiophantineConstantChainAssembly) for
lower_bounds_of_reductions, explicit_bounds_of_reductions, and computable_bounds_of_reductions.
-/

module
public import P.Roth.T.TruncatedCountingAuxiliaryFramework
public import P.Roth.B.BalancedToGeneralBinaryGrowth

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem one_le_coeffNorm_of_squarefree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) : 1 ≤ binaryCoeffNorm F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem balanced_to_general_truncated_count : balancedToGeneralTruncatedCount := by
  intro n d C κ β _ hPos F hF x y hxy hFxyNeZero hHeightThreshold
  obtain ⟨G, u, v, hG, hGNormLe, hu, huv, hv, hcop, hEval⟩ := exists_normalized_coprime_form_eval hF hxy
  obtain ⟨j, hj1, hjBound, hj⟩ := exists_neg_nat_eval_ne_zero hG
  have hF' : SquarefreeHomogeneousForm d (linearChange (-(j : ℤ)) 1 1 0 G) := squarefree_form_linear_change_of_det_unit (Or.inr (by ring)) hG
  have hCoeffNeZero : evalBinary (linearChange (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [eval_linear_change]
    simpa using hj
  have hxv : |x| ≤ v := hv ▸ le_max_left _ _
  have hyv : |y| ≤ v := hv ▸ le_max_right _ _
  have hvPos : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hjOne : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hjLe : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjBound
  have hdNonneg : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hCoprime : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hEvalEq : evalBinary (linearChange (-(j : ℤ)) 1 1 0 G) v (u + j * v) = evalBinary F x y := by
    rw [eval_linear_change, ← hEval]
    congr 1 <;> ring
  have hOneLeNorm : 1 ≤ binaryCoeffNorm F := one_le_coeffNorm_of_squarefree hF
  have hTwistNormPos : 0 < binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (one_le_coeffNorm_of_squarefree hF')
  have hNormNonneg : 0 ≤ binaryCoeffNorm G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTwistNormLe : binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * binaryCoeffNorm F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxNonneg
    calc binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * binaryCoeffNorm G := padded_tensor_linear_change_le _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * binaryCoeffNorm F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) hGNormLe hNormNonneg (by positivity)
  have hHeightEq : pairHeight x y = (v : ℝ) := by
    simp only [pairHeight, hv, Int.cast_max, Int.cast_abs]
  have hFullConstCast : ((fullRangeConstant C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold fullRangeConstant
    push_cast
    ring
  rw [hFullConstCast, hHeightEq] at hHeightThreshold
  rw [hHeightEq]
  have hvLe : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hMinEq : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hvLe
  have hC : (C : ℝ) * (1 + Real.log (binaryCoeffNorm (linearChange (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hMinEq]
    exact mul_one_add_log_le_of_growth_bound hOneLeNorm hTwistNormPos hTwistNormLe hHeightThreshold
  have key := hPos (linearChange (-(j : ℤ)) 1 1 0 G) hF' hCoeffNeZero v (u + j * v) hvPos (by linarith) hCoprime
    (by nlinarith) hw' (by rw [hEvalEq]; exact hFxyNeZero) hC
  rw [hMinEq, hEvalEq] at key
  exact key

end ArithmeticCore.Roth2
