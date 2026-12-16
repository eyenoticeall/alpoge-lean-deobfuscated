/- Reading edition
P.M35427 (project-03) · How does a binomial tail bound compare Witt multi-index counts?

Assuming WeightedSimplexLatticeBounds (w508259) and WeightedSimplexVolumeFormula (w409693, both
P.M48432), witt_count_lt_of_lattice_estimates (w014236, source lines 308–328) proves
binomialWittCountComparison (w645061, P.M64716): for every prime p and n d e ν : ℕ with 1 ≤ n,
0 < e, 2 * (ν + 2) ≤ e + 4, and
  (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomialUpperTail n ((ν + 2) / (e + 4)) < 1,
we have d * (restrictedWeightIndices p n e ν).ncard < (exactWeightIndices p n e).ncard (w727083,
w855480, P.M64716). Here CoordIndex (binaryDepth n) (P.M36453, P.M58536) consists of pairs
(l, j) ∈ Fin 2 × ℕ with j < n and coordWeight p (l, j) = p ^ (j + 1) / p ^ n.

1. Coordinate reindexing and weight sums (lines 10–143). wittCoordOptionEquiv (w583020, lines
   17–50) sends none ↦ (1, 0) (smallest weight p ^ (-(n - 1))) and some k (k : Fin (2 * n - 1)) to
   the remaining 2 * n - 1 coordinates, splitting firstSlotIndices n = {k | k < n} (size n, slot
   l = 0, j < n) from its complement (slot l = 1, 1 ≤ j < n). Prove
   coordWeight (some k) = p ^ j * coordWeight none = p⁻¹ ^ (n - 1 - j) (lines 67–88) and decompose
   indexWeight under 1 and firstSlotWeight (lines 52–59, 90–100). Using ∑_{i ∈ T} p⁻¹ ^ i ≤ 2 for
   2 ≤ p (sum_inv_pow_le_two, lines 102–112), bound both the first-slot sum and its complement by
   2, hence the total sum of all 2 * n - 1 free weights by 4 (lines 114–143).
2. Witt-to-lattice comparison (compare_witt_and_lattice_counts, w725184, lines 168–243). Given
   m : Fin (2 * n - 1) → ℕ with ∑ w_j * m_j ≤ e, completeFreeExponents (w255329, lines 145–166)
   sets the (1, 0) entry to e * p ^ (n - 1) - ∑ p ^ level(k) * m k, injecting into
   exactWeightIndices p n e (lines 211–238). Conversely, restricting a ∈ exactWeightIndices p n e
   to the free coordinates is injective because coordWeight none > 0 fixes a (1, 0) (lines
   192–210), proving exactWeightIndices p n e is finite and injecting restrictedWeightIndices into
   {m | ∑ w_j * m_j ≤ e ∧ ∑_{j ∈ X} w_j * m_j < ν} (lines 228–243).
3. Volume comparison (lattice_count_lt_of_binomial_bound, w455035, lines 245–306). For positive
   w : Fin (2 * n - 1) → ℝ with X.card = n, ∑ w_j ≤ 4, ∑_{j ∈ X} w_j ≤ 2, 0 < e, and
   2 * (ν + 2) ≤ e + 4, apply h1 at (e, ν) (line 255) and h2 at (e + 4, ν + 2) and (e, 0)
   (lines 261–263). Measure monotonicity (with finiteness since the RHS of hC is positive, lines
   267–281) and (e + 4) ^ (2 * n - 1) = (1 + 4 / e) ^ (2 * n - 1) * e ^ (2 * n - 1) yield strict
   d * restricted.ncard < full.ncard and finiteness of the full lattice set (lines 284–306).
4. Main theorem (lines 308–328). Instantiate step 3 with w k = coordWeight p (some k) and
   X = firstSlotIndices n using 2 ≤ p, chain with step 2, and cast back to ℕ.

Boundary cases: d = 0 works (0 < exact.ncard from positive simplex volume). ν = 0 works (both
restricted sets are empty since weights and exponents are nonnegative). In step 3,
2 * (ν + 2) ≤ e + 4 is used only for ν + 2 ≤ e + 4 (lines 257–260); the full hypotheses hsum and
hSumX (line 247) feed linarith at lines 280–281. For n = 1, 2 * n - 1 = 1, the complement of
firstSlotIndices 1 is empty, and both (1, 0) and (0, 0) have weight 1. Although the full lattice
set actually bijects with exactWeightIndices, only the two ncard inequalities are stated.

Small-case check: for n = 1, p = 2, e = 10, ν = 0, d = 1, exactWeightIndices 2 1 10 consists of
{(a, b) ∈ ℕ² : a + b = 10} (size 11 = |{m ∈ ℕ : m ≤ 10}|), restrictedWeightIndices is empty (size
0), and 1 * 0 < 11.

Sole direct caller: P.M86714 (DiophantineConstantChainAssembly, source line 15, inside
assemble_auxiliary_estimate), combined with P.M38481 and P.M89663 and passed to P.M95229.
-/

module
public import P.Roth.W.WeightedSimplexLatticeAndVolume

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial MeasureTheory

private def freeCoordLevel (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem freeCoordLevel_lt (n : ℕ) (k : Fin (2 * n - 1)) : freeCoordLevel n k < n := by
  have := k.2
  unfold freeCoordLevel
  split_ifs <;> omega

private def wittCoordOptionEquiv (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ CoordIndex (binaryDepth n) where
  toFun
    | none => ⟨(1, 0), by simp only [binaryDepth]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, freeCoordLevel n k), freeCoordLevel_lt n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [binaryDepth] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [binaryDepth] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, freeCoordLevel]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, freeCoordLevel, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [binaryDepth] at hj
    fin_cases l
    · simp [freeCoordLevel, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, freeCoordLevel]
        congr 2
        omega

private theorem sum_witt_coords_eq_none_add_sum (n : ℕ) (hn : 1 ≤ n) (f : CoordIndex (binaryDepth n) → ℝ) :
    ∑ v, f v = f (wittCoordOptionEquiv n hn none) + ∑ k, f (wittCoordOptionEquiv n hn (some k)) := by
  rw [← (wittCoordOptionEquiv n hn).sum_comp, Fintype.sum_option]

private theorem binary_index_weight_eq_sum (p n : ℕ) (ω : Fin 2 → ℝ) (a : WittMultiIndex (binaryDepth n)) :
    indexWeight p ω a = ∑ v, ω v.1.1 * coordWeight p v * a v := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def firstSlotIndices (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem card_firstSlotIndices (n : ℕ) (hn : 1 ≤ n) : (firstSlotIndices n).card = n := by
  rw [firstSlotIndices, Fin.card_filter_val_lt]
  omega

private theorem free_coordWeight_eq_pow_mul (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    coordWeight p (wittCoordOptionEquiv n hn (some k)) = (p : ℝ) ^ freeCoordLevel n k * coordWeight p (wittCoordOptionEquiv n hn none) := by
  simp only [coordWeight, wittCoordOptionEquiv, Equiv.coe_fn_mk, binaryDepth]
  ring

private theorem base_coordWeight_mul_pow_eq_one (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    coordWeight p (wittCoordOptionEquiv n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [coordWeight, wittCoordOptionEquiv, Equiv.coe_fn_mk, binaryDepth, zero_add, pow_one, h]
  field_simp

private theorem free_coordWeight_eq_inv_pow (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    coordWeight p (wittCoordOptionEquiv n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - freeCoordLevel n k) := by
  have hl := freeCoordLevel_lt n k
  have h : (p : ℝ) ^ n = p ^ (freeCoordLevel n k + 1) * p ^ (n - 1 - freeCoordLevel n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [coordWeight, wittCoordOptionEquiv, Equiv.coe_fn_mk, binaryDepth]
  rw [h, inv_pow]
  field_simp

private theorem index_weight_one_eq_none_add_sum (p n : ℕ) (hn : 1 ≤ n) (a : WittMultiIndex (binaryDepth n)) :
    indexWeight p 1 a = coordWeight p (wittCoordOptionEquiv n hn none) * a (wittCoordOptionEquiv n hn none) +
      ∑ k, coordWeight p (wittCoordOptionEquiv n hn (some k)) * a (wittCoordOptionEquiv n hn (some k)) := by
  rw [binary_index_weight_eq_sum, sum_witt_coords_eq_none_add_sum n hn]
  simp

private theorem firstSlot_indexWeight_eq_sum (p n : ℕ) (hn : 1 ≤ n) (a : WittMultiIndex (binaryDepth n)) :
    indexWeight p firstSlotWeight a = ∑ k ∈ firstSlotIndices n,
      coordWeight p (wittCoordOptionEquiv n hn (some k)) * a (wittCoordOptionEquiv n hn (some k)) := by
  rw [binary_index_weight_eq_sum, sum_witt_coords_eq_none_add_sum n hn, firstSlotIndices, Finset.sum_filter]
  simp [firstSlotWeight, wittCoordOptionEquiv]

private theorem sum_inv_pow_le_two (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem sum_firstSlot_weights_le_two (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ firstSlotIndices n, coordWeight p (wittCoordOptionEquiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => free_coordWeight_eq_inv_pow p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - freeCoordLevel n k)]
  · exact sum_inv_pow_le_two _ hp _
  · intro k hk k' hk' h
    simp only [firstSlotIndices, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [freeCoordLevel, hk, hk', ite_true] at h
    ext
    omega

private theorem sum_complement_weights_le_two (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (firstSlotIndices n)ᶜ, coordWeight p (wittCoordOptionEquiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => free_coordWeight_eq_inv_pow p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - freeCoordLevel n k)]
  · exact sum_inv_pow_le_two _ hp _
  · intro k hk k' hk' h
    simp only [firstSlotIndices, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [freeCoordLevel, hk, hk', ite_false] at h
    ext
    omega

private theorem sum_coord_weight_some_le_four (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, coordWeight p (wittCoordOptionEquiv n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (firstSlotIndices n)]
  linarith [sum_firstSlot_weights_le_two p n hn hp, sum_complement_weights_le_two p n hn hp]

private def completeFreeExponents (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    WittMultiIndex (binaryDepth n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((wittCoordOptionEquiv n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ freeCoordLevel n k * m k) m

private theorem completeFreeExponents_some (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : completeFreeExponents p n hn e m (wittCoordOptionEquiv n hn (some k)) = m k := by
  simp [completeFreeExponents]

private theorem completeFreeExponents_none (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    completeFreeExponents p n hn e m (wittCoordOptionEquiv n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ freeCoordLevel n k * m k := by
  simp [completeFreeExponents]

private theorem free_weight_sum_eq_base_mul (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, coordWeight p (wittCoordOptionEquiv n hn (some k)) * (m k : ℝ) =
      coordWeight p (wittCoordOptionEquiv n hn none) * ((∑ k, p ^ freeCoordLevel n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [free_coordWeight_eq_pow_mul]
  ring

private theorem compare_witt_and_lattice_counts (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (exactWeightIndices p n e).ncard ∧
    (restrictedWeightIndices p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ firstSlotIndices n, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < coordWeight p (wittCoordOptionEquiv n hn none) := by
    have := base_coordWeight_mul_pow_eq_one p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ coordWeight p (wittCoordOptionEquiv n hn (some k)) := fun k => by
    rw [free_coordWeight_eq_pow_mul]
    positivity
  have hCoordSum : ∀ a ∈ exactWeightIndices p n e,
      ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (a (wittCoordOptionEquiv n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : indexWeight p 1 a = e := ha
    rw [index_weight_one_eq_none_add_sum p n hn a] at ha'
    have : 0 ≤ coordWeight p (wittCoordOptionEquiv n hn none) * (a (wittCoordOptionEquiv n hn none) : ℝ) := by positivity
    linarith
  have hInjOn : Set.InjOn (fun a : WittMultiIndex (binaryDepth n) => fun k => a (wittCoordOptionEquiv n hn (some k)))
      (exactWeightIndices p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (wittCoordOptionEquiv n hn (some k)) = b (wittCoordOptionEquiv n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, coordWeight p (wittCoordOptionEquiv n hn (some k)) * (a (wittCoordOptionEquiv n hn (some k)) : ℝ) =
        ∑ k, coordWeight p (wittCoordOptionEquiv n hn (some k)) * (b (wittCoordOptionEquiv n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : indexWeight p 1 a = e := ha
    have hb' : indexWeight p 1 b = e := hb
    rw [index_weight_one_eq_none_add_sum p n hn] at ha' hb'
    have h0 : (a (wittCoordOptionEquiv n hn none) : ℝ) = b (wittCoordOptionEquiv n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (wittCoordOptionEquiv n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      completeFreeExponents p n hn e m ∈ exactWeightIndices p n e := by
    intro m hm
    have hm' : ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show indexWeight p 1 _ = e
    have hT : (e : ℝ) = coordWeight p (wittCoordOptionEquiv n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (base_coordWeight_mul_pow_eq_one p n hn hp).symm
    rw [free_weight_sum_eq_base_mul] at hm'
    have hle : ∑ k, p ^ freeCoordLevel n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [index_weight_one_eq_none_add_sum p n hn, completeFreeExponents_none]
    simp only [completeFreeExponents_some]
    rw [free_weight_sum_eq_base_mul, Nat.cast_sub hle, hT]
    ring
  have hmono : (exactWeightIndices p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) hInjOn
    rintro _ ⟨a, ha, rfl⟩
    exact hCoordSum a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (completeFreeExponents p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : WittMultiIndex (binaryDepth n) => fun k => a (wittCoordOptionEquiv n hn (some k)))
      ?_ (hInjOn.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : WittMultiIndex (binaryDepth n) => a (wittCoordOptionEquiv n hn (some k))) h
    simpa [completeFreeExponents_some] using this
  · intro a ha
    refine ⟨hCoordSum a ha.1, ?_⟩
    have := ha.2
    rw [firstSlot_indexWeight_eq_sum p n hn] at this
    exact this

private theorem lattice_count_lt_of_binomial_bound (h1 : WeightedSimplexLatticeBounds) (h2 : WeightedSimplexVolumeFormula) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (hSumX : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (hSmall45 : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have hEPos : (0 : ℝ) < e := by exact_mod_cast he
  have hNuReal : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) hNuReal
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX hEPos le_rfl hEPos.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomialUpperTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right hSmall45 hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem witt_count_lt_of_lattice_estimates (h1 : WeightedSimplexLatticeBounds) (h2 : WeightedSimplexVolumeFormula) : binomialWittCountComparison := by
  intro p _ n d e ν hn he hν hTailLtOne
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hWeightPos : ∀ k, 0 < coordWeight p (wittCoordOptionEquiv n hn (some k)) := fun k => by
    rw [free_coordWeight_eq_inv_pow p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := lattice_count_lt_of_binomial_bound h1 h2 n d e ν (fun k => coordWeight p (wittCoordOptionEquiv n hn (some k)))
    (firstSlotIndices n) hn hWeightPos (card_firstSlotIndices n hn) (sum_coord_weight_some_le_four p n hn hp)
    (sum_firstSlot_weights_le_two p n hn hp) he hν hTailLtOne
  obtain ⟨hA, hB⟩ := compare_witt_and_lattice_counts p n e ν hn hfin
  have : (d : ℝ) * ((restrictedWeightIndices p n e ν).ncard : ℝ) < ((exactWeightIndices p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((restrictedWeightIndices p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ firstSlotIndices n, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, coordWeight p (wittCoordOptionEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((exactWeightIndices p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end ArithmeticCore.Roth2
