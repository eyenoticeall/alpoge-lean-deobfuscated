/- Reading edition
P.M48624 (project-03) · Why is binomialUpperTail n subhomogeneous on [0, 1 / 2]?

binomial_upper_tail_scaling (w607924, source lines 63–68) proves BinomialUpperTailScaling (w654539,
P.M58536): for n : ℕ with 1 ≤ n, c ∈ [0, 1], and s ∈ [0, 1 / 2],
  binomialUpperTail n (c * s) ≤ c * binomialUpperTail n s
(w027890, P.M21204). Writing n = m + 1, the proof establishes convexity on [0, 1 / 2] via Bernstein
polynomials:

1. Bernstein form (upperTailPoly, w576151, lines 10–11; binomialUpperTail_eq_eval, w195660, lines
   13–20). Define P_m = ∑ i ∈ Finset.range (m + 1), bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)
   in ℝ[X] and check binomialUpperTail (m + 1) s = P_m.eval s for all s : ℝ.
2. Telescoping derivative (derivative_upperTailPoly, w375887, lines 22–33). Differentiate each
   summand with bernsteinPolynomial.derivative_succ and telescope via Finset.sum_range_sub'; the
   top term at index 2 * m + 1 vanishes by bernsteinPolynomial.eq_zero_of_lt, giving
   derivative P_m = (2 * m + 1) * bernsteinPolynomial ℝ (2 * m) m.
3. Monotonicity on [0, 1 / 2] (derivative_upperTailPoly_monotoneOn, w505658, lines 35–47). Evaluate
   (derivative P_m).eval z = (2 * m + 1) * (2 * m).choose m * (z * (1 - z)) ^ m. For
   0 ≤ x ≤ y ≤ 1 / 2, 0 ≤ x * (1 - x) ≤ y * (1 - y) (as y * (1 - y) - x * (1 - x) =
   (y - x) * (1 - x - y) ≥ 0), so the derivative is monotone increasing on [0, 1 / 2].
4. Convexity and scaling (binomialUpperTail_convexOn, w550601, lines 49–58; binomialUpperTail_zero,
   w565253, lines 60–61; main theorem, lines 63–68). MonotoneOn.convexOn_of_deriv gives convexity of
   binomialUpperTail (m + 1) on [0, 1 / 2]. Applying it to c * s + (1 - c) * 0 and rewriting
   binomialUpperTail (m + 1) 0 = 0 finishes the proof.

Boundary cases: for n = 1 (m = 0), binomialUpperTail 1 s = s and equality holds throughout. At
c = 0, c = 1, or s = 0, the bound is an equality; at s = 1 / 2 it gives tail(n, c / 2) ≤ c / 2.
The restriction s ≤ 1 / 2 is sharp for n ≥ 2: for n = 2, tail(2, z) = 3 * z ^ 2 - 2 * z ^ 3 is
concave on [1 / 2, 1], and at s = 1, c = 3 / 4, tail(2, 3 / 4) = 27 / 32 > 3 / 4 = c * tail(2, 1).
(n = 0 is excluded by 1 ≤ n, though 0 ≤ 0 also holds trivially.)

Small-case check: for n = 2 (m = 1), P_1(s) = 3 * s ^ 2 - 2 * s ^ 3 and
P_1'(s) = 6 * s * (1 - s) = 3 * choose 2 1 * s * (1 - s). At s = 1 / 2 and c = 1 / 2,
P_1(1 / 4) = 5 / 32 ≤ 1 / 4 = (1 / 2) * P_1(1 / 2).

Sole direct caller: P.M86714 (DiophantineConstantChainAssembly, source line 14, inside
assemble_auxiliary_estimate).
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open Polynomial

private def upperTailPoly (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)

private theorem binomialUpperTail_eq_eval (m : ℕ) (s : ℝ) :
    binomialUpperTail (m + 1) s = (upperTailPoly m).eval s := by
  rw [binomialUpperTail, upperTailPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show m + 1 - 1 - i = 2 * m + 1 - (m + 1 + i) by omega]
  simp [bernsteinPolynomial]

private theorem derivative_upperTailPoly (m : ℕ) :
    derivative (upperTailPoly m) = ((2 * m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (2 * m) m := by
  have h : ∀ i, derivative (bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)) =
      ((2 * m + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ (2 * m) (m + i) -
        bernsteinPolynomial ℝ (2 * m) (m + (i + 1))) := by
    intro i
    rw [show m + 1 + i = m + i + 1 by omega, bernsteinPolynomial.derivative_succ,
      show 2 * m + 1 - 1 = 2 * m by omega, Nat.add_assoc m i 1]
  have hs := Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * m) (m + i)) (m + 1)
  rw [upperTailPoly, derivative_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hs,
    bernsteinPolynomial.eq_zero_of_lt ℝ (show 2 * m < m + (m + 1) by omega), add_zero,
    sub_zero]

private theorem derivative_upperTailPoly_monotoneOn (m : ℕ) :
    MonotoneOn (fun x => (derivative (upperTailPoly m)).eval x) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have e : ∀ z : ℝ, (derivative (upperTailPoly m)).eval z =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) * (z * (1 - z)) ^ m := by
    intro z
    rw [derivative_upperTailPoly, bernsteinPolynomial, show 2 * m - m = m by omega]
    simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, mul_pow]
    ring
  simp only [e]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) (by positivity)
  · nlinarith [hx.1, hx.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]

private theorem binomialUpperTail_convexOn (m : ℕ) : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (binomialUpperTail (m + 1)) := by
  have hf : binomialUpperTail (m + 1) = fun s => (upperTailPoly m).eval s := funext (binomialUpperTail_eq_eval m)
  have hd :
      deriv (fun s => (upperTailPoly m).eval s) = fun x => (derivative (upperTailPoly m)).eval x :=
    funext fun x => Polynomial.deriv _
  rw [hf]
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (Polynomial.continuous _).continuousOn
    (Polynomial.differentiable _).differentiableOn ?_
  rw [interior_Icc, hd]
  exact (derivative_upperTailPoly_monotoneOn m).mono Set.Ioo_subset_Icc_self

private theorem binomialUpperTail_zero (m : ℕ) : binomialUpperTail (m + 1) 0 = 0 := by
  simp [binomialUpperTail]

theorem binomial_upper_tail_scaling : BinomialUpperTailScaling := by
  intro n c s hn hc0 hc1 hs0 hs1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (binomialUpperTail_convexOn m).2 (show s ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hs0, hs1⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num) hc0 (sub_nonneg.2 hc1) (by ring)
  simpa [binomialUpperTail_zero] using h

end ArithmeticCore.Roth2

end
