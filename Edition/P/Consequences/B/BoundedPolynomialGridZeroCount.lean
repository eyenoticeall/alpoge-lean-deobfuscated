/- Reading edition
P.M81358 · How many tuples in a finite grid can satisfy some nonzero bounded integer polynomial?

In P.M51105, Bounded2 e H (v992012) for H ∈ ℤ[X_0, ..., X_{m-1}] means H.totalDegree ≤ e and
∑ a ∈ H.support, (H.coeff a).natAbs ≤ 2^e, and Exceptional2 e u means there exists nonzero H
with Bounded2 e H and aeval u H = 0. The exported theorem exceptional_grid_count_bound
(w684976, source lines 143–173) proves ExceptionalTupleCount (w838012, P.M64160): for all
e, m : ℕ, any field K of characteristic zero, any family U : Fin m → Finset K of finite sets
(not necessarily equal), and any R : ℕ with 1 ≤ R and R ≤ #(U j) for all j,
  #{u ∈ ∏ j, U j | Exceptional2 e u} * R ≤ 2^((e + 2)^(m + 2)) * #(∏ j, U j).
[CharZero K] is essential so that Int.castRingHom K is injective and preserves H ≠ 0.

1. Finiteness and cardinality of bounded polynomials (w603358, source lines 11–39; w979340,
   lines 85–121). Every H satisfying Bounded2 e H is supported inside the exponent box
   M = [0, e]^m of size at most (e + 1)^m (since each variable degree is at most totalDegree
   ≤ e), and every coefficient satisfies |H.coeff s| ≤ 2^e (since (H.coeff s).natAbs ≤ the
   support sum ≤ 2^e, and equals 0 outside support), giving 2^(e + 1) + 1 choices per
   monomial. Restricting coefficients to M is injective on {H | Bounded2 e H}, proving
   finiteness and #s ≤ (2^(e + 1) + 1)^((e + 1)^m) for any Finset s of such polynomials.
2. Single-polynomial grid bound (w262656, source lines 41–76). Fix nonzero H with
   H.totalDegree ≤ e and map it to p ∈ K[X_0, ..., X_{m-1}] via Int.castRingHom K.
   Injectivity (from CharZero K) gives p ≠ 0 and preserves support, so degreeOf i p ≤ e for
   each i. Applying schwartz_zippel_sum_degreeOf in ℚ≥0, using #(U i) ≥ R ≥ 1, bounds
   ∑ i, degreeOf i p / #(U i) ≤ m * e / R; clearing the positive denominators ∏ #(U i) and R
   and casting back to ℕ yields #{u ∈ ∏ U | aeval u H = 0} * R ≤ m * e * #(∏ U).
3. Absorbing the factor (w903233, source lines 78–83; v159485, lines 123–141). Induction on m
   gives 1 + m * e ≤ (e + 1)^m (Bernoulli's inequality). With P = (e + 1)^m ≤ (e + 2)^m = Q,
   2^(e + 1) + 1 ≤ 2^(e + 2) and m * e ≤ 2^(m * e) yield
     (2^(e + 1) + 1)^P * (m * e) ≤ 2^((e + 2) P + m * e) ≤ 2^((e + 2)^(m + 2)),
   since m * e ≤ P ≤ Q and (e + 2) P + P ≤ (e + 2)² Q.
4. Union bound over all nonzero bounded polynomials (w684976, source lines 143–173). Every
   exceptional grid tuple lies in the union of zero sets over nonzero H in T = toFinset of
   step 1. Applying card_biUnion_le, summing step 2 over nonzero H ∈ T (at most #T terms),
   and applying steps 1 and 3 gives the bound (cast from ℕ to ℝ at line 173).

Boundary and sanity checks: at e = 0 or m = 0, every nonzero Bounded2 e H is a nonzero
constant polynomial, so it has no zeros and m * e = 0, giving 0 ≤ 0 in step 2 and in the
intermediate union sum (and 0 ≤ 2^((e + 2)^(m + 2)) * #(∏ U) in the main theorem). At
e = 1, m = 1, Bounded2 1 H means deg H ≤ 1 and |a₀| + |a₁| ≤ 2, which holds for 13
polynomials (including 0, so 12 nonzero), inside the (2² + 1)^((1 + 1)¹) = 25 box elements,
and 25 * 1 = 25 ≤ 2^(3³) = 2²⁷. (1 ≤ R excludes R = 0, where 0 * 0 ≤ RHS holds trivially.)

Called by P.M05309 (effective_height_results) via P.M23267 (valuation_obstruction_of_bounds).
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset MvPolynomial ArithmeticCore.V.Vojta
open scoped Classical

private theorem finite_bounded_polynomials (e m : ℕ) : {H : MvPolynomial (Fin m) ℤ | Bounded2 e H}.Finite := by
  let M : Finset (Fin m →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => e)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ s ∈ H.support, s ∈ M := by
    intro H hH s hs
    rw [Finset.mem_Iic, Finsupp.le_def]
    intro i
    simpa using (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ s,
      H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH s
    have habs : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
      · rw [notMem_support_iff.mp hs]
        simp
    have : |H.coeff s| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact abs_le.mp this
  let g : {H : MvPolynomial (Fin m) ℤ // Bounded2 e H} → (M → Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) :=
    fun H s => ⟨H.1.coeff s, hcoeff H.1 H.2 s⟩
  have hg : Function.Injective g := by
    rintro ⟨H, hH⟩ ⟨H', hHPrimeBdd⟩ hEq
    refine Subtype.ext (MvPolynomial.ext _ _ fun s => ?_)
    by_cases hs : s ∈ M
    · exact congrArg Subtype.val (congrFun hEq ⟨s, hs⟩)
    · rw [notMem_support_iff.mp fun h => hs (hsupp H hH s h),
        notMem_support_iff.mp fun h => hs (hsupp H' hHPrimeBdd s h)]
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg)

private theorem grid_zero_count_mul_le {K : Type} [Field K] [CharZero K] {m e : ℕ} (H : MvPolynomial (Fin m) ℤ)
    (hH : H ≠ 0) (he : H.totalDegree ≤ e) (U : Fin m → Finset K) (R : ℕ) (hR : 1 ≤ R)
    (hU : ∀ j, R ≤ #(U j)) :
    #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R ≤ m * e * #(Fintype.piFinset U) := by
  set p : MvPolynomial (Fin m) K := map (Int.castRingHom K) H with hp
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, ← map_zero (map (Int.castRingHom K)), (map_injective _ hinj).eq_iff]
    exact hH
  have hDegOf : ∀ i, degreeOf i p ≤ e := by
    intro i
    have : degreeOf i p < e + 1 := by
      rw [degreeOf_lt_iff (Nat.succ_pos e)]
      intro s hs
      rw [hp, support_map_of_injective _ hinj] at hs
      exact Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans he))
    omega
  have hAevalEval : ∀ u : Fin m → K, aeval u H = eval u p := fun u => by
    rw [hp, eval_map, aeval_def, algebraMap_int_eq]
  have hFilterEq : ((Fintype.piFinset U).filter fun u => aeval u H = 0) =
      (Fintype.piFinset fun i => U i).filter fun u => eval u p = 0 := by
    simp only [hAevalEval]
  have hSchwartz := schwartz_zippel_sum_degreeOf hp0 U
  rw [← hFilterEq] at hSchwartz
  have hpos : (0 : NNRat) < ∏ i, (#(U i) : NNRat) :=
    Finset.prod_pos fun i _ => by exact_mod_cast (hR.trans (hU i))
  have hRPos : (0 : NNRat) < R := by exact_mod_cast hR
  have hsum : ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ m * e / R := by
    calc ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ ∑ _i : Fin m, (e : NNRat) / R :=
          Finset.sum_le_sum fun i _ => div_le_div₀ (by positivity) (by exact_mod_cast hDegOf i) hRPos
            (by exact_mod_cast hU i)
      _ = m * e / R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hq := hSchwartz.trans hsum
  rw [div_le_div_iff₀ hpos hRPos] at hq
  rw [Fintype.card_piFinset]
  exact_mod_cast hq

private theorem one_add_mul_le_succ_pow (e : ℕ) : ∀ m : ℕ, 1 + m * e ≤ (e + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have := one_add_mul_le_succ_pow e m
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (e + 1) this, Nat.zero_le (m * e ^ 2)]

private theorem card_bounded_polynomials_le (e m : ℕ) (s : Finset (MvPolynomial (Fin m) ℤ)) (hs : ∀ H ∈ s, Bounded2 e H) :
    #s ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := by
  let M : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin m => range (e + 1)).image Finsupp.equivFunOnFinite.symm
  have hM : #M ≤ (e + 1) ^ m := card_image_le.trans (by simp)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ x ∈ H.support, x ∈ M := by
    intro H hH x hx
    refine mem_image.2 ⟨⇑x, Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_), by simp⟩
    exact (monomial_le_degreeOf i hx).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ x, H.coeff x ∈ Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH x
    have habs : (H.coeff x).natAbs ≤ 2 ^ e := by
      by_cases hx : x ∈ H.support
      · exact (single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hx).trans hH.2
      · rw [notMem_support_iff.mp hx]
        simp
    have : |H.coeff x| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact mem_Icc.2 (abs_le.mp this)
  calc #s ≤ #(Fintype.piFinset fun _ : M => Icc (-(2 ^ e : ℤ)) (2 ^ e)) := by
        refine card_le_card_of_injOn (fun H x => H.coeff x) ?_ ?_
        · intro H hH
          exact Fintype.mem_piFinset.2 fun x => hcoeff H (hs H (mem_coe.1 hH)) x
        · intro H hH H' hHPrimeInSet h
          refine MvPolynomial.ext _ _ fun x => ?_
          by_cases hx : x ∈ M
          · exact congrFun h ⟨x, hx⟩
          · rw [notMem_support_iff.mp fun h' => hx (hsupp H (hs H (mem_coe.1 hH)) x h'),
              notMem_support_iff.mp fun h' => hx (hsupp H' (hs H' (mem_coe.1 hHPrimeInSet)) x h')]
    _ = (2 ^ (e + 1) + 1) ^ #M := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ e := ⟨_, rfl⟩
        rw [pow_succ, ← hq, show (2 : ℤ) ^ e = (q : ℤ) by rw [hq]; push_cast; rfl]
        omega
    _ ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := Nat.pow_le_pow_right (Nat.succ_pos _) hM

private theorem polynomial_count_factor_le_pow (e m : ℕ) : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ (e + 2) ^ (m + 2) := by
  have h1 : 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 2) := by
    show 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 1 + 1)
    rw [pow_succ]
    have := @Nat.one_le_two_pow (e + 1)
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = (e + 1) ^ m := ⟨_, rfl⟩
  have h2 : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) ≤ 2 ^ ((e + 2) * P) := by
    rw [hP]; exact (Nat.pow_le_pow_left h1 _).trans (le_of_eq (pow_mul 2 (e + 2) ((e + 1) ^ m)).symm)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (e + 2) ^ m := ⟨_, rfl⟩
  have hPQ : P ≤ Q := by rw [hP, hQ]; exact Nat.pow_le_pow_left (by omega) m
  have hmeLeP : m * e ≤ P := by have := one_add_mul_le_succ_pow e m; omega
  have hExpSumLePow : (e + 2) * P + m * e ≤ (e + 2) ^ (m + 2) := by
    rw [pow_add, ← hQ]
    nlinarith [Nat.mul_le_mul_right ((e + 2) ^ 2) hPQ, Nat.zero_le (P * e ^ 2), Nat.zero_le (P * e)]
  calc (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ ((e + 2) * P) * 2 ^ (m * e) :=
        Nat.mul_le_mul h2 Nat.lt_two_pow_self.le
    _ = 2 ^ ((e + 2) * P + m * e) := by rw [pow_add]
    _ ≤ 2 ^ (e + 2) ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) hExpSumLePow

theorem exceptional_grid_count_bound : ExceptionalTupleCount := by
  intro e m K _ _ U R hR hU
  set T := (finite_bounded_polynomials e m).toFinset with hT
  have hsub : ((Fintype.piFinset U).filter fun u => Exceptional2 e u) ⊆
      (T.filter fun H => H ≠ 0).biUnion fun H => (Fintype.piFinset U).filter fun u => aeval u H = 0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨H, hWitnessNeZero, hHBounded, hHVanishes⟩ := hu.2
    rw [Finset.mem_biUnion]
    refine ⟨H, Finset.mem_filter.mpr ⟨?_, hWitnessNeZero⟩, Finset.mem_filter.mpr ⟨hu.1, hHVanishes⟩⟩
    rw [hT, Set.Finite.mem_toFinset]
    exact hHBounded
  have hle : #((Fintype.piFinset U).filter fun u => Exceptional2 e u) * R ≤
      #T * (m * e) * #(Fintype.piFinset U) := by
    calc #((Fintype.piFinset U).filter fun u => Exceptional2 e u) * R
        ≤ (∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0)) * R :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _H ∈ T.filter (fun H => H ≠ 0), m * e * #(Fintype.piFinset U) := by
          refine Finset.sum_le_sum fun H hH => ?_
          rw [Finset.mem_filter, hT, Set.Finite.mem_toFinset] at hH
          exact grid_zero_count_mul_le H hH.2 hH.1.1 U R hR hU
      _ ≤ #T * (m * e * #(Fintype.piFinset U)) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = #T * (m * e) * #(Fintype.piFinset U) := by ring
  have hCardT : #T ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) :=
    card_bounded_polynomials_le e m T fun H hH => by rwa [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hH
  have hD := hle.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hCardT).trans (polynomial_count_factor_le_pow e m)))
  exact_mod_cast hD

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
