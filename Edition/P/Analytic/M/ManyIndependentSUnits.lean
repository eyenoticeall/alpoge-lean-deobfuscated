/- Reading edition
P.M26586 (project-zeros) · How many S-units of a number field are distinct modulo n-th powers?

For a number field K, let n : ℕ with hn : 3 ≤ n, let ζ : K satisfy hζ : IsPrimitiveRoot ζ n, and
let S : Finset (Ideal (𝓞 K)) satisfy hS : ∀ p ∈ S, p.IsMaximal. Then exists_many_independent_sUnits
(w295323, source lines 36–189) produces a finset F : Finset Kˣ such that
  n ^ (S.card + nrComplexPlaces K) ≤ F.card,
every u ∈ F lies in sUnitSubgroup K S (w066961, P.M51919), and any u, v ∈ F satisfying
u * v⁻¹ ∈ nthPowerSubgroup K n (w223195, P.M63431) are equal.

Two private helpers precede the main theorem:
- maxIdeal_ne_bot (w314306, lines 24–25): every maximal ideal p : Ideal (𝓞 K) satisfies p ≠ ⊥, via
  Ideal.bot_lt_of_maximal and RingOfIntegers.not_isField K.
- valuation_prime_pow (w645989, lines 27–34): for maximal p, arbitrary q : Ideal (𝓞 K), and m : ℕ,
  primeMultiplicity K (p ^ m) q = if q = p then m else 0 (v490912, P.M51919).

Proof of exists_many_independent_sUnits:
1. Setup (lines 42–79). Obtain the valuation homomorphism V : Kˣ →* Multiplicative (S → ℤ) at
   line 42 via P.M53333, and a uniform exponent m > 0 making every nonzero ideal's m-th power
   principal at line 43 via P.M02017. Put U := sUnitSubgroup K S, define the sublattice
   Λ : Submodule ℤ (S → ℤ) as the image of U under toAdd ∘ V (lines 56–64), and let
   ι₀ : (𝓞 K)ˣ →* Kˣ be the natural unit embedding. By P.M37870, ι₀ maps (𝓞 K)ˣ into U
   (lines 68–73), and toAdd (V (ι₀ u)) = 0 because Ideal.span {u} = ⊤ = 1 (lines 74–79).
2. Finite-index inclusion m • (S → ℤ) ⊆ Λ (lines 80–112). For each p : S, pick x : 𝓞 K with
   Ideal.span {x} = p.1 ^ m (necessarily x ≠ 0) and set π p = Units.mk0 x. By P.M37870 and
   IsPrime.le_of_pow_le, π p ∈ U; by valuation_prime_pow, toAdd (V (π p)) = (m : ℤ) • Pi.single p 1.
   Taking the ℤ-linear combination with coefficients v p yields (m : ℤ) • v ∈ Λ for all v : S → ℤ.
3. Lattice lifts and global units (lines 113–123). P.M04815 yields b : S → (S → ℤ) in Λ such that
   ∑ c i • b i = n • w (w ∈ Λ) implies n ∣ c i; choose s : S → Kˣ in U with toAdd (V (s i)) = b i.
   Extracting hnPos : 0 < n (line 116), P.M17010 gives n ∣ Units.torsionOrder K and P.M30302 gives
   F₀ : Finset (𝓞 K)ˣ with n ^ (Units.rank K + 1) ≤ F₀.card, pairwise distinct modulo (𝓞 K)ˣⁿ.
   Define f (u, c) = ι₀ u * ∏ i, s i ^ (c i : ℕ) ∈ U, so toAdd (V (f (u, c))) = ∑ (c i : ℤ) • b i.
4. Coset distinctness on F₀ ×ˢ univ (lines 124–168). Suppose β : Kˣ satisfies
   β ^ n = f (u, c) * (f (u', c'))⁻¹. First P.M09203 puts β ∈ U (lines 130–131). Applying toAdd ∘ V
   gives ∑ (c i - c' i) • b i = n • toAdd (V β), so P.M04815 gives n ∣ c i - c' i, and
   |c i - c' i| < n forces c = c' (lines 132–146). Cancelling the s i factors leaves
   β ^ n = ι₀ (u * u'⁻¹), whence n • toAdd (V β) = 0 and thus V β = 1 (lines 148–159). P.M07319
   lifts β to γ : (𝓞 K)ˣ with ι₀ γ = β (lines 160–161); injectivity of Units.map gives
   u * u'⁻¹ = γ ^ n, so u = u' by F₀'s distinctness property (lines 162–168).
5. Assembly (lines 169–189). Set F = (F₀ ×ˢ univ).image f. Applying step 4 with β = 1 shows f is
   injective on F₀ ×ˢ univ (lines 170–172), giving F.card = F₀.card * n ^ S.card (lines 173–174).
   From card_eq_nrRealPlaces_add_nrComplexPlaces and unfolding Units.rank,
   nrComplexPlaces K ≤ Units.rank K + 1, so n ^ (S.card + nrComplexPlaces K) ≤
   n ^ (Units.rank K + 1) * n ^ S.card ≤ F₀.card * n ^ S.card = F.card (lines 175–182).
   Membership in U and distinctness modulo nthPowerSubgroup K n follow from step 3 and step 4
   (lines 183–189).

Boundary cases: S may be empty (S.card = 0, Λ is the zero module on ∅ → ℤ, and F = F₀.image ι₀). In
valuation_prime_pow, q need not be maximal or nonzero, and m = 0 gives multiplicity 0. Although
hn : 3 ≤ n is assumed (which together with hζ forces nrRealPlaces K = 0, so
nrComplexPlaces K = Units.rank K + 1), the proof does not use nrRealPlaces K = 0: it extracts
0 < n at line 116 and bounds nrComplexPlaces K ≤ Units.rank K + 1 directly for any number field K.

Small-case check: for K = ℚ(ζ₃) and n = 3, nrRealPlaces K = 0, nrComplexPlaces K = 1,
Units.rank K = 0, and Units.torsionOrder K = 6 (cubes in μ₆ are {±1}, leaving 3 cosets). With
S = ∅ the bound is 3 ^ 1 = 3 (e.g. {1, ζ₃, ζ₃²}); with S = {Ideal.span {1 - ζ₃}} the bound is
3 ^ 2 = 9, realized by {ζ₃ ^ a * (1 - ζ₃) ^ b : 0 ≤ a, b < 3}.

Sole direct external caller: P.M16968 (KummerRealizationAvoidingPrimes, source lines 126–129),
which uses F to lower-bound ((nthPowerSubgroup K n).subgroupOf (sUnitSubgroup K S)).index (the
index of nthPowerSubgroup K n ∩ sUnitSubgroup K S inside sUnitSubgroup K S).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.E.ExistenceOfSValuationHomomorphism
import P.Analytic.S.SUnitsWithTrivialValuationAreUnits
import P.Analytic.I.IdealPowersBecomePrincipal
import P.Analytic.S.SUnitMembershipFromSupport
import P.Analytic.S.SUnitSubgroupIsRootClosed
import P.Analytic.L.LatticeFamilyWithDivisibleCoefficients
import P.Analytic.P.PrimitiveRootOrderDividesTorsion
import P.Analytic.M.ManyUnitsDistinctModuloPowers

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma maxIdeal_ne_bot (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'

private lemma valuation_prime_pow (p q : Ideal (𝓞 K)) (hp : p.IsMaximal) (m : ℕ) :
    RayNormReciprocity.NormIndex.primeMultiplicity K (p ^ m) q = if q = p then m else 0 := by
  unfold RayNormReciprocity.NormIndex.primeMultiplicity
  have hirr : Irreducible p := (Ideal.prime_of_isPrime (maxIdeal_ne_bot p hp) hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq, Multiset.count_nsmul,
    Multiset.count_singleton]
  split_ifs <;> simp

theorem exists_many_independent_sUnits {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ F : Finset Kˣ, n ^ (S.card + nrComplexPlaces K) ≤ F.card ∧
      (∀ u ∈ F, u ∈ RayNormReciprocity.NormIndex.sUnitSubgroup K S) ∧
      ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ nthPowerSubgroup K n → u = v := by
  classical
  obtain ⟨V, hV⟩ := exists_sValuation_hom S hS
  obtain ⟨m, hm0, hm⟩ := (exists_pow_ideal_principal (K := K))
  set U := RayNormReciprocity.NormIndex.sUnitSubgroup K S with hU
  have hmul : ∀ x y : Kˣ, Multiplicative.toAdd (V (x * y)) =
      Multiplicative.toAdd (V x) + Multiplicative.toAdd (V y) := by
    intro x y; rw [map_mul, toAdd_mul]
  have hinv : ∀ x : Kˣ, Multiplicative.toAdd (V x⁻¹) = - Multiplicative.toAdd (V x) := by
    intro x; rw [map_inv, toAdd_inv]
  have hPowZ : ∀ (x : Kˣ) (k : ℤ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_zpow, toAdd_zpow]
  have hPowNat : ∀ (x : Kˣ) (k : ℕ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_pow, toAdd_pow]
  let Λ : Submodule ℤ (S → ℤ) :=
    { carrier := {w | ∃ u ∈ U, Multiplicative.toAdd (V u) = w}
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hvMemU, rfl⟩
        exact ⟨u * v, U.mul_mem hu hvMemU, hmul u v⟩
      zero_mem' := ⟨1, U.one_mem, by rw [map_one, toAdd_one]⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨u ^ c, U.zpow_mem hu c, hPowZ u c⟩ }
  have hUMem : ∀ u ∈ U, Multiplicative.toAdd (V u) ∈ Λ := fun u hu => ⟨u, hu, rfl⟩
  let ι₀ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have hCoe : ∀ u : (𝓞 K)ˣ, ((ι₀ u : Kˣ) : K) = ((u : 𝓞 K) : K) := fun u => rfl
  have hUnitsMem : ∀ u : (𝓞 K)ˣ, ι₀ u ∈ U := by
    intro u
    refine mem_sUnitSubgroup_of_support_subset S (u : 𝓞 K) (ι₀ u) (hCoe u) ?_
    intro q hq hle
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, top_le_iff] at hle
    exact absurd hle hq.ne_top
  have hUnitsValZero : ∀ u : (𝓞 K)ˣ, Multiplicative.toAdd (V (ι₀ u)) = 0 := by
    intro u; funext p
    rw [hV (u : 𝓞 K) (ι₀ u) (hCoe u) p, Pi.zero_apply]
    unfold RayNormReciprocity.NormIndex.primeMultiplicity
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero, Nat.cast_zero]
  have hSingle : ∀ p : S, ∃ π ∈ U,
      Multiplicative.toAdd (V π) = (m : ℤ) • Pi.single p (1 : ℤ) := by
    intro p
    have hSp := hS p.1 p.2
    obtain ⟨x, hx⟩ := hm p.1 (maxIdeal_ne_bot p.1 hSp)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.mpr rfl] at hx
      exact (pow_ne_zero m (maxIdeal_ne_bot p.1 hSp)) hx.symm
    have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
    refine ⟨Units.mk0 (x : K) hxK, ?_, ?_⟩
    · refine mem_sUnitSubgroup_of_support_subset S x _ rfl ?_
      intro q hq hle
      rw [hx] at hle
      have hpq : p.1 ≤ q := by
        have := hq.isPrime
        exact Ideal.IsPrime.le_of_pow_le hle
      rw [← hSp.eq_of_le hq.ne_top hpq]
      exact p.2
    · funext q
      rw [hV x _ rfl q, hx, valuation_prime_pow p.1 q.1 hSp m]
      by_cases h : q = p
      · subst h; simp
      · have h' : q.1 ≠ p.1 := fun h' => h (Subtype.ext h')
        simp [h, h']
  choose π hPiMemU hPiValSingle using hSingle
  have hΛ : ∀ v : S → ℤ, (m : ℤ) • v ∈ Λ := by
    intro v
    have hmSmulEq : (m : ℤ) • v = ∑ p : S, v p • Multiplicative.toAdd (V (π p)) := by
      funext q
      simp [hPiValSingle, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [hmSmulEq]
    exact Λ.sum_mem fun p _ => Λ.smul_mem _ (hUMem _ (hPiMemU p))
  obtain ⟨b, hbMem, hb⟩ := exists_family_coeffs_dvd_of_smul_mem Λ (m := (m : ℤ)) (by exact_mod_cast hm0) hΛ (n : ℤ)
  have hBasisLift : ∀ i, ∃ u ∈ U, Multiplicative.toAdd (V u) = b i := fun i => hbMem i
  choose s hsU hsb using hBasisLift
  have hnPos : 0 < n := by omega
  obtain ⟨F₀, hFZeroCard, hF₀⟩ := exists_units_distinct_mod_pow hnPos (dvd_torsionOrder_of_primitiveRoot hnPos hζ)
  let f : (𝓞 K)ˣ × (S → Fin n) → Kˣ := fun a => ι₀ a.1 * ∏ i, s i ^ (a.2 i : ℕ)
  have hfU : ∀ a, f a ∈ U := fun a =>
    U.mul_mem (hUnitsMem a.1) (U.prod_mem fun i _ => U.pow_mem (hsU i) _)
  have hVf : ∀ a, Multiplicative.toAdd (V (f a)) = ∑ i, ((a.2 i : ℕ) : ℤ) • b i := by
    intro a
    simp only [f, hmul, hUnitsValZero, zero_add, map_prod, toAdd_prod, hPowNat, hsb, natCast_zsmul]
  have key : ∀ a ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)),
      ∀ a' ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)), f a * (f a')⁻¹ ∈ nthPowerSubgroup K n → a = a' := by
    rintro ⟨u, c⟩ ha ⟨u', c'⟩ ha' hfRatioPow
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at ha ha'
    obtain ⟨β, hβ⟩ := hfRatioPow
    simp only [powMonoidHom_apply] at hβ
    have hBetaMemU : β ∈ U :=
      mem_sUnitSubgroup_of_pow_mem S hnPos β (hβ ▸ U.mul_mem (hfU _) (U.inv_mem (hfU _)))
    have hsum : ∑ i, (((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)) • b i =
        (n : ℤ) • Multiplicative.toAdd (V β) := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ
      simp only [hmul, hinv, hPowNat, hVf] at h1
      rw [natCast_zsmul, h1]
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_add_neg, add_smul, neg_smul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hc : c = c' := by
      funext i
      have hd := hb _ _ (hUMem β hBetaMemU) hsum i
      have h1 := (c i).isLt
      have h2 := (c' i).isLt
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      apply Fin.ext
      omega
    subst hc
    have hβ' : β ^ n = ι₀ (u * u'⁻¹) := by
      rw [hβ, map_mul, map_inv]
      simp only [f]
      group
    have hVOne : V β = 1 := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ'
      simp only [hPowNat, hUnitsValZero] at h1
      have h2 : Multiplicative.toAdd (V β) = 0 := by
        rcases smul_eq_zero.mp h1 with h | h
        · omega
        · exact h
      exact toAdd_eq_zero.mp h2
    obtain ⟨γ, hγ⟩ := exists_unit_of_sUnit_valuation_trivial S hS V hV β hBetaMemU hVOne
    have hGammaEq : ι₀ γ = β := Units.ext (by rw [hCoe]; exact hγ)
    have hQuot : u * u'⁻¹ = γ ^ n := by
      apply Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
        (IsFractionRing.injective (𝓞 K) K)
      change ι₀ (u * u'⁻¹) = ι₀ (γ ^ n)
      rw [map_pow, hGammaEq, hβ']
    have huu' : u = u' := hF₀ u ha u' ha' ⟨γ, hQuot⟩
    rw [huu']
  refine ⟨(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))).image f, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))) := by
      intro a ha a' ha' h
      exact key a ha a' ha' ⟨1, by simp [h]⟩
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
    have hrank : nrComplexPlaces K ≤ Units.rank K + 1 := by
      have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
      unfold Units.rank
      omega
    calc n ^ (S.card + nrComplexPlaces K) ≤ n ^ (S.card + (Units.rank K + 1)) :=
          Nat.pow_le_pow_right hnPos (by omega)
      _ = n ^ (Units.rank K + 1) * n ^ S.card := by rw [pow_add, mul_comm]
      _ ≤ F₀.card * n ^ S.card := Nat.mul_le_mul_right _ hFZeroCard
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hfU a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
    rw [key a ha a' ha' hxy]

end

end Deduction2.ZetaDivisibility.CoverStatement
