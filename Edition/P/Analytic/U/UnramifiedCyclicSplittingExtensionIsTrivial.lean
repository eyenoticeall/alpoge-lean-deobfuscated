/- Reading edition
P.M25860 · Why is a cyclic unramified totally complex extension trivial when S-primes split?

In project-zeros (namespace Deduction2.ZetaDivisibility.CoverStatement, v648205.w538264.w107924,
source line 10), let `L/K` be a Galois extension of number fields (`K, L : Type`, line 16). The
main theorem `finrank_eq_one_of_unramified_of_frob_eq_one` (v779947, source lines 51–102) assumes:
`hcyc : IsCyclic Gal(L/K)`, `hK : ∀ v : InfinitePlace K, v.IsComplex`, `hUnramified2` (no maximal
ideal of `𝓞 K` satisfies `isRamifiedPrime K L p`, w988379, P.M96595, line 4), a `Finset` `S` of
ideals with `hS : ∀ p ∈ S, p.IsMaximal` (unused in the proof body), `hPrimeSet :`
`HasSupportedIdealRepresentatives K (· ∈ S)` (w853607, P.M51919, line 5), and `hFrobeniusEqOne`
(`arithmeticFrobeniusOrOne K L p = 1` for all `p ∈ S`, v254319); it proves `Module.finrank K L = 1`.

1. Lifting ideals supported on `S` via relative norms: `private theorem`
   `exists_norm_preimage_of_supported` (w883806, source lines 19–49) derives commutativity of
   `Gal(L/K)` from `IsCyclic.commGroup` (lines 25–28) and runs
   `UniqueFactorizationMonoid.induction_on_prime` on any nonzero `J : Ideal (𝓞 K)` whose containing
   maximal ideals all lie in `S` (lines 29–49) to find `B ≠ ⊥` in `𝓞 L` with
   `Ideal.relNorm (𝓞 K) B = J`. The zero case contradicts `J ≠ ⊥` (line 30); a unit ideal equals
   `⊤`, lifted by `⊤` (lines 31–34); for `a * p` with `p` prime (lines 35–49), `p ≠ ⊥` is maximal
   and in `S` (lines 37–40), so `exists_prime_norm_of_trivial_frob` (w889021, P.M88849, line 8,
   applied at lines 41–42) gives `P` with `relNorm P = p` (hence `P ≠ ⊥`, lines 44–47), the
   induction hypothesis lifts `a` to `idealPreimage ≠ ⊥` (line 43), and `P * idealPreimage` lifts
   `a * p` by multiplicativity of `Ideal.relNorm` (lines 48–49).
2. Ray-norm lower bound at modulus `⊤` (lines 57–62): `cyclic_ray_norm_lower_bound` (w276177,
   P.M33510, line 7, applied at line 57) yields `m₀ ≠ ⊥` whose containing maximal ideals are
   exactly the ramified primes of `L/K`, with `Module.finrank K L ≤ rayNormQuotientCard K L m`
   (w618426) for every nonzero `m ≤ m₀`. Since no maximal ideal ramifies, `Ideal.exists_le_maximal`
   forces `m₀ = ⊤` (lines 58–61), giving `Module.finrank K L ≤ rayNormQuotientCard K L ⊤` (line 62).
3. Triviality of the ray-norm quotient at `⊤` (lines 63–100): every nonzero `a : 𝓞 K` satisfies
   `satisfiesRayCondition K L ⊤ a` (w930419, lines 63–67), since `a - 1 ∈ ⊤` is trivial and the
   real-place positivity clause is vacuous by `hK`. Every ideal is coprime to `⊤` and its map to
   `𝓞 L` (lines 68–75). For each `I : CoprimeNonzeroIdeal K ⊤` (w504818), `hPrimeSet` gives
   `J ≠ ⊥` supported on `S` and nonzero `a, b : 𝓞 K` with `span {a} * I = span {b} * J` (line 80).
   Step 1 supplies `B ≠ ⊥` with `relNorm B = J` (line 81), witnessing `rayNormRelation K L ⊤ I.1 ⊤`
   (w139705) via `(a, b, ⊤, B)` (lines 82–83). Hence the quotient is a `Subsingleton` (lines 84–96)
   and finite of cardinality `≤ 1` (lines 97–100).
4. Conclusion (lines 101–102): combine `1 ≤ Module.finrank K L` (`Module.finrank_pos`) with
   `Module.finrank K L ≤ rayNormQuotientCard K L ⊤ ≤ 1` via `omega`.

Small-case check and boundaries: for `K = ℚ(i)` (totally complex, class number `1`), `S = ∅`
satisfies `HasSupportedIdealRepresentatives` (with `J = ⊤`), `hFrobeniusEqOne` is vacuous, and
every cyclic unramified extension of `ℚ(i)` is trivial. Dropping `hK` fails: `K = ℚ(√3)` has class
number `1` (`S = ∅`), yet `ℚ(√3, i) / ℚ(√3)` is cyclic of degree `2` and unramified at all finite
primes (ramified only at the real places). Dropping `hFrobeniusEqOne` fails: `K = ℚ(√−5)` is
totally complex of class number `2`, `S = {(2, 1 + √−5)}` supplies representatives, and the Hilbert
class field `ℚ(√−5, i) / ℚ(√−5)` is cyclic of degree `2` and everywhere unramified (with nontrivial
Frobenius on `S`).

Imported only by P.M70874 (LocalPowerSUnitsAreGlobalPowers).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.C.CyclicRayNormQuotientLowerBound
import P.Analytic.S.SplitPrimesAndTrivialRayQuotient

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem exists_norm_preimage_of_supported [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p)
    (S : Finset (Ideal (𝓞 K)))
    (hFrobeniusEqOne : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hPMaximal : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p hPMaximal Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := RayNormReciprocity.exists_prime_norm_of_trivial_frob hab hPMaximal (hUnramified2 p hPMaximal)
      (hFrobeniusEqOne p hpS)
    obtain ⟨idealPreimage, hIdealPreimageNeBot, hRelNormEqA⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * idealPreimage, mul_ne_zero hP0 hIdealPreimageNeBot, ?_⟩
    rw [map_mul, hP, hRelNormEqA]

theorem finrank_eq_one_of_unramified_of_frob_eq_one [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ RayNormReciprocity.isRamifiedPrime K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hPrimeSet : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S)) (hFrobeniusEqOne : ∀ p ∈ S, RayNormReciprocity.arithmeticFrobeniusOrOne K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, hModulusRamifiedIff, hle⟩ := RayNormReciprocity.cyclic_ray_norm_lower_bound K L hcyc
  have hmZeroTop : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact hUnramified2 p hp ((hModulusRamifiedIff p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq hmZeroTop.symm)
  have hSatisfiesRayTop : ∀ a : 𝓞 K, a ≠ 0 → RayNormReciprocity.satisfiesRayCondition K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : RayNormReciprocity.rayNormQuotientCard K L ⊤ ≤ 1 := by
    unfold RayNormReciprocity.rayNormQuotientCard
    have key : ∀ I : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤, RayNormReciprocity.rayNormRelation K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, hJNeBot, heq, hsupp⟩ := hPrimeSet I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := exists_norm_preimage_of_supported hcyc hUnramified2 S hFrobeniusEqOne J hJNeBot hsupp
      refine ⟨a, b, ⊤, B, hSatisfiesRayTop a ha, hSatisfiesRayTop b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : RayNormReciprocity.CoprimeNonzeroIdeal K ⊤ => RayNormReciprocity.rayNormRelation K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end Deduction2.ZetaDivisibility.CoverStatement
