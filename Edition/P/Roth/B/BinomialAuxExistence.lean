/- Reading edition
P.M95229 (project-03) · How does the Witt count inequality yield the auxiliary criterion?

Assuming hC : binomialWittCountComparison (w645061, P.M64716), binomial_aux_exists_of_count
(w357085, source lines 9–10) proves BinomialTailAuxiliaryCriterion (w078308, P.M58536). Given
n d e ν : ℕ with 1 ≤ n, 0 < e, 2 * (ν + 2) ≤ e + 4, and
  (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomialUpperTail n ((ν + 2) / (e + 4)) < 1,
it yields CommonWeightedAuxiliaryExists n d e ν (for every prime p and d primitive binary Witt
linear forms, a nonzero exact-weight-e polynomial lying in every weightIdeal2 at threshold ν).

1. Introduce n, d, e, ν and the four hypotheses hn, he, hν, hc (line 9).
2. Reorder the prime quantifier by passing fun p _ => hC p n d e ν hn he hν hc (which supplies
   d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard for every prime
   p) directly to aux_exists_of_index_count (w158426, P.M87136) (line 10).

Boundary cases: d = 0 is allowed (0 < 1 holds trivially, and aux_exists_of_index_count asks for
0 < (exactWeightIndices p n e).ncard). ν = 0 is also allowed (2 * 2 ≤ e + 4 holds for all e : ℕ).
The hypotheses 1 ≤ n, 0 < e, and 2 * (ν + 2) ≤ e + 4 are forwarded verbatim to hC.

Small-case check: for n = 1, d = 1, ν = 0, binomialUpperTail 1 s = s. At e = 1 the product is
(1 + 4) * (2 / 5) = 2 ≥ 1 (does not trigger); at e = 10, (1 + 4 / 10) * (2 / 14) = 1 / 5 < 1, so
hC supplies the strict count inequality and aux_exists_of_index_count produces Q ≠ 0 of weight 10.

Sole direct caller: P.M86714 (DiophantineConstantChainAssembly, source line 15, inside
assemble_auxiliary_estimate), which feeds it the output of P.M35427.
-/

module
public import P.Roth.A.AuxiliaryPolynomialDimensionCount

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem binomial_aux_exists_of_count (hC : binomialWittCountComparison) : BinomialTailAuxiliaryCriterion := fun n d e ν hn he hν hc =>
  aux_exists_of_index_count n d e ν fun p _ => hC p n d e ν hn he hν hc

end ArithmeticCore.Roth2
