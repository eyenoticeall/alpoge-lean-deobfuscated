/- Reading edition
P.M41827 · How does a three-set sum-product bound give growth of h-fold sums or products?

Given a finite subset A of a number field F with [F : ℚ] ≤ d and h ≥ 2, write S_j = sums2 j A
and P_j = productSet j A (P.M81064) for the images of Fin j → A under finite sums and finite
products: repetitions are allowed and each value is counted once. (For j = 0, S_0 = {0} and
P_0 = {1}, even if A = ∅.) The exported theorem many_terms_of_three_set_bound (w903923,
source lines 138–209) proves SumProductTelescoping (v152670, P.M64160): if N₀ : ℕ → ℕ → ℕ
satisfies 1 ≤ N₀ d n for all d, n and gives a three-set bound SumProductWith2 N₀ (P.M90735)
for nonempty finite A, B, C ⊂ F with 0 ∉ A, 0 ∉ C, #A, #B, #C ≤ N, and N₀ d n ≤ N, then for
every h ≥ 2, d, n : ℕ, number field F with [F : ℚ] ≤ d, and nonempty finite A ⊂ F (now
allowing 0 ∈ A), with n' = h² (n + 1) - 1,
  (#A)^(h - 1/(n + 1)) ≤ (2 * N₀ d n')^h * max(#S_h, #P_h).

1. Basic properties of S_j and P_j (source lines 11–66). Inclusion A ⊆ S_1, P_1 (w310675,
   w486577), stepping A + S_j ⊆ S_{j+1} and A * P_j ⊆ P_{j+1} via Fin.cons (w024784,
   w366835), tuple-count bounds #S_j, #P_j ≤ #A^j (w094665, w739920), nonemptiness for A
   nonempty (w996095, w650406), monotonicity in A (w651942, w875951), and 0 ∉ P_j when
   0 ∉ A and F is a field (w887825).
2. Locating a slow step (source lines 68–93). By Nat.le_induction (w325354, lines 68–80), if
   n > 0, n ≤ f 1, and n^(1 - δ) * f j < f (j + 1) for all 1 ≤ j < h, then
   n^(j - δ (j - 1)) ≤ f j for 1 ≤ j ≤ h. Contrapositively (w630970, lines 82–93), for n ≥ 1,
   ε ≥ 0, n ≤ f 1, h ≥ 1, and f h < n^(h - ε), taking δ = ε / h and using h - ε ≤ h - (ε/h)(h - 1)
   (since ε / h ≥ 0) yields some 1 ≤ j < h with f (j + 1) ≤ n^(1 - ε/h) * f j.
3. Zero-free case with constant 1 (w693088, source lines 95–136). Assume h ≥ 2, ε > 0, A
   nonempty, 0 ∉ A, and N₀ ≤ #A, with the three-set bound at exponent -(ε / h / h). If
   max(#S_h, #P_h) < (#A)^(h - ε), step 2 picks independent indices 1 ≤ j, k < h with slow
   growth for S and P. Applying the three-set bound to B = S_j, C = P_k, and N = #A^h (using
   #A ≤ #A^h since h ≥ 2, #S_j ≤ #A^j ≤ N, #P_k ≤ #A^k ≤ N, and 0 ∉ P_k; 0 ∈ S_j is allowed)
   gives loss N^(-(ε/h/h)) = (#A)^(-(ε/h)), contradicting A + S_j ⊆ S_{j+1} or
   A * P_k ⊆ P_{k+1}.
4. Allowing 0 ∈ A and removing the threshold (w903923, source lines 138–209). Set
   ε = 1/(n + 1) (so 0 < ε ≤ 1), n' = h² (n + 1) - 1 (so n' + 1 = h² (n + 1) since h ≥ 2),
   and M = N₀ d n' ≥ 1, and split on #(A.erase 0) vs M (using #A ≤ #(A.erase 0) + 1):
   - If #(A.erase 0) < M (lines 170–179), then #A ≤ M, so (#A)^(h - ε) ≤ M^h and dividing by
     (2M)^h gives at most 2^(-h) ≤ 1 ≤ max(#S_h, #P_h) (as S_h is nonempty).
   - If M ≤ #(A.erase 0) (lines 180–204), then 1 ≤ #(A.erase 0) and #A ≤ 2 #(A.erase 0).
     Since h - ε ≥ 0, (#A)^(h - ε) ≤ 2^h * #(A.erase 0)^(h - ε), step 3 applies to A.erase 0,
     monotonicity lifts back to A, and dividing by M^h ≥ 1 keeps the inequality.
   Multiplying by 2^h * M^h = (2M)^h > 0 closes the theorem (lines 205–209).

Sanity check: take h = 2, n = 1 (ε = 1/2, n' = 7, 1/(n' + 1) = 1/8 = ε / h²) and M = 2. For
A = {0, 1, 2} (#A = 3), S_2 = {0, 1, 2, 3, 4} (#S_2 = 5), P_2 = {0, 1, 2, 4} (#P_2 = 4), and
3^(3/2) < 5.20 ≤ (2 * 2)^2 * 5 = 80. For A = {0} (#(A.erase 0) = 0 < M), 1^(3/2) = 1 ≤
(2M)^2 * 1.

Called by P.M05309 (effective_height_results) to deduce ManyTerms2 from ThreeSets2 via
P.M64160 (cases_of_input_bound) and the tower absorption in P.M38159.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset
open scoped Pointwise Classical

private theorem subset_sums_one {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ sums2 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem subset_prods_one {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ productSet 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem add_sums_subset_sums_succ {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + sums2 j A ⊆ sums2 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem mul_prods_subset_prods_succ {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * productSet j A ⊆ productSet (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem card_sums_le_pow {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(sums2 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem card_prods_le_pow {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(productSet j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem sums_nonempty {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (sums2 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem prods_nonempty {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (productSet j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem sums_mono {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    sums2 h A ⊆ sums2 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem prods_mono {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    productSet h A ⊆ productSet h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem zero_not_mem_prods {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ productSet j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem pow_le_of_step_growth {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hStepDistLe : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro hjSuccLeH
    have hExpStepEq : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [hExpStepEq, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (hStepDistLe j hj (by omega)).le

private theorem exists_slow_growth_step {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := pow_le_of_step_growth (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have hhPos : (0 : ℝ) < h := by exact_mod_cast hh
  have hExpGapLe : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε hhPos.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn hExpGapLe).trans hfh)) (lt_irrefl _)

private theorem many_term_growth_of_three_sets {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums2 h A) : ℝ) (#(productSet h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have hCardPos : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, hjLtH, hjs⟩ := exists_slow_growth_step hn1 hε.le (fun j => (#(sums2 j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_sums_one A)) (by omega) hs
  obtain ⟨k, hkGeOne, hkLtH, hkp⟩ := exists_slow_growth_step hn1 hε.le (fun j => (#(productSet j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_prods_one A)) (by omega) hp
  have hCardLePow : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (sums2 j A) (productSet k A) (#A ^ h) hA (sums_nonempty hA j) (prods_nonempty hA k) h0
    (zero_not_mem_prods h0 k) hCardLePow ((card_sums_le_pow A j).trans (Nat.pow_le_pow_right hA.card_pos hjLtH.le))
    ((card_prods_le_pow A k).trans (Nat.pow_le_pow_right hA.card_pos hkLtH.le)) (hN.trans hCardLePow)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have hhCastNeZero : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hCardPos.le]
    congr 1
    field_simp
  have hRpowSubSplit : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add hCardPos, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + sums2 j A) : ℝ) ≤ #(sums2 (j + 1) A) := by
      exact_mod_cast card_le_card (add_sums_subset_sums_succ A j)
    have : (#(sums2 (j + 1) A) : ℝ) ≤ #A * #(sums2 j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hRpowSubSplit] at hjs
      linarith
    linarith
  · have hsub : (#(A * productSet k A) : ℝ) ≤ #(productSet (k + 1) A) := by
      exact_mod_cast card_le_card (mul_prods_subset_prods_succ A k)
    have : (#(productSet (k + 1) A) : ℝ) ≤ #A * #(productSet k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hRpowSubSplit] at hkp
      linarith
    linarith

theorem many_terms_of_three_set_bound : SumProductTelescoping := by
  intro N₀ hN0 hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hEpsDef
  obtain ⟨ε', hEpsPrimeDef⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hEpsPrimeDef, hEpsDef]; positivity
  have hEpsLe : ε' ≤ 1 := by
    rw [hEpsPrimeDef, hEpsDef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hEpsPrimeLe : ε' ≤ ε := hEpsPrimeDef.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have hnSucc : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast hnSucc
    have hhCastNeZero : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, hEpsPrimeDef, hEpsDef]; field_simp
  set M : ℕ := N₀ d n' with hMDef
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hN0 d n'
  have hMNe : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums2 h A) : ℝ) (#(productSet h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have hTwoLe : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(sums2 h A) : ℝ) (#(productSet h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (sums_nonempty hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with hEraseLtM | hMLeErase
    · have hCardLeM : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hCardLeM h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have hEraseCardGeOne : 1 ≤ #(A.erase 0) := (hN0 d n').trans hMLeErase
      have hA' : (A.erase 0).Nonempty := card_pos.mp hEraseCardGeOne
      have key := many_term_growth_of_three_sets hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        hMLeErase
      have hmono : max (#(sums2 h (A.erase 0)) : ℝ) (#(productSet h (A.erase 0)) : ℝ) ≤
          max (#(sums2 h A) : ℝ) (#(productSet h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sums_mono (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (prods_mono (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have hSubEpsNonneg : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 hSubEpsNonneg).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
