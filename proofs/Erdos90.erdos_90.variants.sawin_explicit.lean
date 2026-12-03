import FormalConjectures.ErdosProblems.«90»
import Mathlib

/-!
# Sawin's explicit bound

We combine a finite multiquadratic construction and a lattice estimate
with a proof of the required unbounded tower. The tower argument uses a
finite filtration inequality, central extensions and quadratic norm bounds.
The final step compares partial zeta functions by translation of a weighted
lattice sum. Attribution for adapted project proofs appears in the sections below.
-/

section
/-!
# Sawin's explicit bound using an absolute class number estimate

This route uses 42 quadratic generators and 376 inert primes, all 1 modulo 4.
The greater multiplicity makes a Minkowski representative and a convergent
series at 17/16 sufficient. It avoids the relative residue estimate.

H1 is the infinite extension input from Sawin, arXiv:2605.20579, Lemma 11.
H2 is the finite multiquadratic construction. H3 is a one-field estimate.
The transfer lemmas below are adapted from @rautej1's R1.H2.R1.H1.R1.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
open NumberField Module Real Filter EuclideanGeometry
open scoped NumberField EuclideanGeometry

/-- The inert case of the totally real tower construction. -/
def H1 : Prop :=
  ∀ (T S : List ℕ), T.Nodup → S.Nodup →
    (∀ q ∈ T, q.Prime ∧ q % 2 = 1) → T.prod % 4 = 3 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p) →
    4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 →
    ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
      (r : {q : ℕ // q ∈ T} → M),
      (∀ q, (r q)^2 = (q.val : M)) → Algebra.adjoin ℚ (Set.range r) = ⊤ →
      finrank ℚ M = 2^T.length →
      ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F)
        (_ : IsTotallyReal F) (_ : Algebra M F),
        N ≤ finrank ℚ F ∧ differentIdeal (𝓞 M) (𝓞 F) = ⊤ ∧
        ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
          Nat.card (P.primesOver (𝓞 F)) = finrank M F

/-- Adjoin the positive square roots. Control the discriminant and all
unramified local degrees away from the radicands. -/
def H2 : Prop :=
  ∀ (L S : List ℕ), L.Nodup → (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    12 * L.prod ≤ 2^254 →
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∀ q ∈ L, q < p) →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsTotallyReal M)
      (r : {q : ℕ // q ∈ L ++ [3]} → M),
      (∀ q, (r q)^2 = (q.val : M)) ∧ Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
      finrank ℚ M = 2^(L ++ [3]).length ∧
      |(discr M : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ M ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2

/-- A finite field-to-plane bound. There is no asymptotic class number input. -/
def H3 : Prop :=
  ∀ (S : List ℕ), S.Nodup → S.length = 376 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1) → 144 * S.prod^2 + 1 < (2^133)^70 →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
      |(discr F : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ F →
      (∀ q ∈ ([3,5,7] : List ℕ), ∃ x : F, x^2 = q) →
      (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2) →
      ∃ U : Finset ℝ², ((2:ℝ)^270)^finrank ℚ F ≤ U.card ∧
        (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ)

section Transfer
variable {M F : Type*} [Field M] [NumberField M] [Field F] [NumberField F] [Algebra M F]

theorem ef_eq_one_of_split_count (p : Ideal (𝓞 M)) [p.IsPrime]
    (split : Nat.card (p.primesOver (𝓞 F)) = Module.finrank M F)
    (Q : p.primesOver (𝓞 F)) :
    Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1 := by
  classical
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let mass := fun q : p.primesOver (𝓞 F) => q.1.ramificationIdx (𝓞 M) * q.1.inertiaDeg (𝓞 M)
  have total : ∑ q : p.primesOver (𝓞 F), mass q = Module.finrank M F := by
    rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
    exact Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
  have ge (q : p.primesOver (𝓞 F)) : 1 ≤ mass q :=
    Nat.mul_pos (Ideal.ramificationIdx_pos q.1 _) (Ideal.inertiaDeg_pos q.1 _)
  have one : mass Q = 1 := by
    by_contra h
    have lt : (∑ _ : p.primesOver (𝓞 F), 1) < ∑ q : p.primesOver (𝓞 F), mass q :=
      Finset.sum_lt_sum (fun q _ => ge q) ⟨Q,Finset.mem_univ _, Nat.lt_of_le_of_ne (ge Q) (Ne.symm h)⟩
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,split,total,lt_self_iff_false] at lt
  exact (mul_eq_one_iff_of_one_le (Ideal.ramificationIdx_pos Q.1 _) (Ideal.inertiaDeg_pos Q.1 _)).mp one

private theorem abs_discr_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem baseTower_transfer {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.1.ramificationIdx ℤ = e p ∧ P.1.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.1.ramificationIdx ℤ = e p ∧ Q.1.inertiaDeg ℤ ≤ 2) := by
  refine ⟨?_,?_,?_⟩
  · have d : (discr F).natAbs = (discr M).natAbs ^ Module.finrank M F := by
      simpa [unram] using natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        M (𝓞 M) F (𝓞 F)
    calc
      |(discr F : ℝ)| = |(discr M : ℝ)| ^ Module.finrank M F := by
        simpa only [abs_discr_natAbs, Nat.cast_pow] using congrArg (Nat.cast (R:=ℝ)) d
      _ ≤ (R ^ Module.finrank ℚ M) ^ Module.finrank M F :=
        pow_le_pow_left₀ (abs_nonneg _) root _
      _ = _ := by rw [← pow_mul,Module.finrank_mul_finrank]
  · intro q hq
    obtain ⟨x,hx⟩ := radicals q hq
    exact ⟨algebraMap M F x, by simpa using congrArg (algebraMap M F) hx⟩
  · intro p hp Q
    let B := Q.1.under (𝓞 M)
    let P := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) B
    obtain ⟨he,hf⟩ := base p hp P
    obtain ⟨heQ,hfQ⟩ := split p hp Q
    simpa only [Ideal.ramificationIdx_tower (R:=ℤ) B Q.1,Ideal.inertiaDeg_tower (R:=ℤ) B Q.1,
      heQ,hfQ,mul_one] using And.intro he hf

theorem baseTower_of_split_count {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.ramificationIdx ℤ = e p ∧ P.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      Nat.card (P.primesOver (𝓞 F)) = Module.finrank M F) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.ramificationIdx ℤ = e p ∧ Q.inertiaDeg ℤ ≤ 2) := by
  obtain ⟨d,r,localData⟩ := baseTower_transfer root radicals
    (fun p hp P => base p hp P.1 P.2) unram (fun p hp Q => by
      let P := Q.1.under (𝓞 M)
      let basePrime := Ideal.primesOver.mk (Ideal.span {(p:ℤ)}) P
      exact ef_eq_one_of_split_count P (split p hp P basePrime.2)
        (Ideal.primesOver.mk P Q.1))
  exact ⟨d,r,fun p hp Q hQ => localData p hp ⟨Q,hQ⟩⟩

end Transfer

lemma nonsquare {p D : ℕ} (pr : p.Prime) (large : 3 < p) (one : p % 4 = 1)
    (test : (D % p)^((p-1)/2) % p = p-1) : ∀ x : ℕ, x*x % p ≠ D % p := by
  intro x hx
  rw [← hx, ← Nat.pow_mod, ← sq, ← pow_mul, show 2*((p-1)/2) = p-1 by omega] at test
  by_cases h : p ∣ x
  · have hz := Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega : p-1 ≠ 0))
    omega
  · have hm := Nat.ModEq.pow_card_sub_one_eq_one pr (pr.coprime_iff_not_dvd.mpr h).symm
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega

lemma small_factor_test {p : ℕ} (lo : 191 < p) (hi : p < 14400)
    (cop : Nat.gcd p (Nat.factorial 120) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm le dvd
  have bound : Nat.sqrt p < 120 := Nat.sqrt_lt.mpr (by omega)
  have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) (by omega : m ≤ 120))
  rw [cop] at h
  have := Nat.le_of_dvd (by decide) h
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  intro tower base finite
  let L : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
  let T := L ++ [3]
  let S : List ℕ :=
    [197,241,257,313,373,389,409,421,449,457,461,541,557,569,577,593,
     617,641,673,757,761,797,821,829,853,857,881,929,937,1021,1033,1129,
     1181,1213,1229,1249,1277,1301,1373,1381,1433,1493,1601,1693,1697,1709,1733,1741,
     1753,1777,1801,1861,1873,1889,1949,1973,1993,2053,2069,2081,2089,2137,2141,2153,
     2221,2237,2269,2297,2309,2333,2357,2377,2389,2393,2441,2477,2549,2557,2593,2693,
     2741,2777,2801,2833,2861,2897,2909,2953,2957,2969,3037,3049,3061,3089,3109,3121,
     3137,3169,3209,3217,3221,3253,3301,3329,3361,3373,3389,3433,3449,3461,3469,3529,
     3533,3541,3593,3613,3637,3697,3701,3769,3793,3797,3881,3889,3929,4021,4073,4093,
     4133,4157,4217,4229,4241,4289,4297,4337,4349,4373,4397,4421,4441,4457,4481,4493,
     4549,4649,4729,4793,4813,4861,4877,4937,4957,4969,4993,5021,5077,5113,5189,5197,
     5209,5261,5273,5297,5309,5381,5393,5417,5437,5449,5477,5501,5521,5569,5581,5693,
     5701,5741,5857,5881,6073,6113,6121,6197,6217,6221,6229,6301,6353,6389,6421,6449,
     6473,6481,6521,6661,6673,6781,6833,6857,6977,6997,7001,7013,7057,7069,7121,7129,
     7253,7297,7309,7349,7417,7481,7489,7517,7537,7541,7589,7681,7817,7853,7901,7937,
     7949,7993,8009,8053,8101,8117,8161,8233,8273,8293,8297,8329,8377,8389,8429,8501,
     8513,8581,8669,8693,8713,8737,8753,8761,8837,8861,8893,8929,8969,9001,9013,9029,
     9041,9049,9173,9241,9257,9277,9281,9293,9341,9433,9437,9497,9533,9601,9649,9677,
     9949,9973,10009,10037,10093,10133,10141,10177,10253,10273,10301,10321,10333,10337,10433,10501,
     10513,10529,10597,10601,10613,10733,10753,10781,10789,10861,10949,10957,10993,11093,11117,11149,
     11173,11177,11197,11257,11261,11321,11329,11353,11369,11393,11489,11549,11597,11617,11621,11633,
     11777,11833,11897,11969,11981,12037,12041,12277,12301,12329,12373,12377,12401,12409,12421,12457,
     12517,12553,12569,12613,12641,12653,12689,12697,12713,12721,12821,12893,12953,12973,13001,13037,
     13109,13121,13177,13229,13241,13297,13309,13381,13397,13421,13441,13513,13553,13577,13597,13613,
     13633,13649,13669,13681,13693,13709,13729,13781]
  have aux : T.Nodup ∧ (∀ q ∈ T, q.Prime ∧ q % 2 = 1) ∧ T.prod % 4 = 3 ∧
      L.Nodup ∧ (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧ 12 * L.prod ≤ 2^254 ∧
      (∀ q ∈ L, q ≤ 191) ∧ ∀ q ∈ ([3,5,7] : List ℕ), q ∈ T := by
    unfold T L
    decide +kernel
  obtain ⟨tn,odd,parity,ln,lp,dc,small,sub⟩ := aux
  have sorted : S.IsChain (· < ·) := by unfold S; decide +kernel
  have sn := sorted.pairwise.nodup
  have budget : 4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 := by
    unfold T L S
    decide +kernel
  have len : S.length = 376 := by unfold S; decide +kernel
  have cost : 144 * S.prod^2 + 1 < (2^133)^70 := by unfold S; decide +kernel
  have tests : S.all (fun p => decide (191 < p ∧ p < 14400 ∧ p % 4 = 1 ∧
      Nat.gcd p (Nat.factorial 120) = 1 ∧ (T.prod % p)^((p-1)/2) % p = p-1)) = true := by
    unfold T L S
    decide +kernel
  have info (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 191 < p ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p := by
    obtain ⟨lo,hi,one,cop,test⟩ := of_decide_eq_true (List.all_eq_true.mp tests p hp)
    have pr := small_factor_test lo hi cop
    exact ⟨pr,lo,one,nonsquare pr (by omega) one test⟩
  obtain ⟨M,fM,nM,tM,r,sq,gen,degree,root,localM⟩ := base L S ln lp dc (by
    intro p hp
    obtain ⟨pr,lo,_⟩ := info p hp
    exact ⟨pr,by omega,fun q hq => (small q hq).trans_lt lo⟩)
  have ext := tower T S tn sn odd parity
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2⟩) budget M r sq gen degree
  have rad : ∀ q ∈ ([3,5,7] : List ℕ), ∃ x : M, x^2=q :=
    fun q hq => ⟨r ⟨q,sub q hq⟩,sq _⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by decide : (270:ℕ) ≠ 0))).eventually
      (eventually_gt_atTop (N:ℝ))).exists_forall_of_atTop
  obtain ⟨F,fF,nF,rF,alg,large,unram,split⟩ := ext D
  obtain ⟨disc,radF,localF⟩ := baseTower_of_split_count (S := S) (e := fun _ => 1)
    root rad localM unram split
  obtain ⟨U,size,pairs⟩ := finite S sn len
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2.1⟩) cost F disc radF localF
  have gt : N < U.card := Nat.cast_lt.mp ((hD _ large).trans_le size)
  have hn1 : (1:ℝ) ≤ U.card := by exact_mod_cast (by omega : 1 ≤ U.card)
  exact ⟨U.card, (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
    (1.014114 : ℝ) ≤ 1 + 1/70)).trans pairs, gt⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
end

section
/-! Finite multiquadratic construction. Adapted from @ValyKay, PR 164266,
and @rautej1's residue-degree proof in R1.H2.R1.H1.R1. The ramification
argument uses the action of inertia on the individual square roots. -/
/- Residue degrees in a multiquadratic Galois extension of the rationals
divide two, including primes ramified in that extension. -/
namespace OMA.SawinLocal
open NumberField
open scoped NumberField

theorem exponent_two_of_quadratic_generators {A K : Type*} [Field A] [Field K] [Algebra A K]
    (s : Set K) (gen : Algebra.adjoin A s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : A, x^2=algebraMap A K b) (σ : K ≃ₐ[A] K) : σ^2=1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  obtain ⟨b,hb⟩ := quadratic x hx
  have h2 : (σ x)^2=x^2 := by rw [← map_pow,hb,σ.commutes]
  change σ (σ x) = x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

theorem inertia_dvd_exponent {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {n : ℕ} (expo : ∀ σ : Gal(M/ℚ), σ^n=1)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ∣ n := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p:ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nonzero : pI ≠ ⊥ := by simp [pI,hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nonzero
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ring.HasFiniteQuotients.finiteQuotient nonzero
  let := Ring.HasFiniteQuotients.finiteQuotient <|
    Ideal.ne_bot_of_mem_primesOver nonzero (Ideal.primesOver.mk pI P).2
  let := Fintype.ofFinite (ℤ ⧸ pI)
  let := Fintype.ofFinite (𝓞 M ⧸ P)
  let := Ideal.Quotient.field pI
  let := Ideal.Quotient.field P
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) := IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  have := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/ℚ) pI P frob
  have localExp : τ^n=1 := Subtype.ext (expo τ.1)
  have lifted : frob^n=1 := by rw [← hτ,← map_pow,localExp,map_one]
  have deg := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal pI P,← deg]
  exact orderOf_dvd_of_pow_eq_one lifted

open Polynomial in
theorem galois_of_quadratic_generators {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b) : IsGalois ℚ M := by
  refine isGalois_iff.mpr ⟨inferInstance,normal_iff.mpr fun z => ⟨.of_finite _ _,?_⟩⟩
  apply IntermediateField.splits_of_mem_adjoin (F:=ℚ) (K:=M) (L:=M) (S:=s) (x:=z)
  · intro x hx
    obtain ⟨b,hb⟩ := quadratic x hx
    let f : ℚ[X] := X^2-C b
    have factor : f.map (algebraMap ℚ M) = (X-C x)*(X-C (-x)) := by
      simp only [f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hb,map_pow,map_neg]
      ring
    have root : aeval x f=0 := by simp [f,hb]
    have div := Polynomial.map_dvd (algebraMap ℚ M) (minpoly.dvd ℚ x root)
    rw [factor] at div
    exact ⟨.of_finite _ _,((Splits.X_sub_C x).mul (Splits.X_sub_C (-x))).of_dvd
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) div⟩
  · rw [IntermediateField.adjoin_eq_top_of_algebra (F:=ℚ) (S:=s) gen]
    trivial

theorem multiquadratic_inertia_le_two {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  have := galois_of_quadratic_generators s gen quadratic
  exact Nat.le_of_dvd (by decide)
    (inertia_dvd_exponent (exponent_two_of_quadratic_generators s gen quadratic) hp P)

theorem radical_generated_inertia {M : Type*} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2=(q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r)=⊤)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  apply multiquadratic_inertia_le_two (Set.range r) gen _ hp P
  rintro x ⟨q,rfl⟩
  exact ⟨q.val,by simpa using sq q⟩

end OMA.SawinLocal

/-!
Ramification away from a list of quadratic generators.
An inertia automorphism can only change signs. A sign change forces the
underlying odd prime to divide the radicand.
-/

namespace SawinUniform
open NumberField Polynomial
open scoped NumberField

theorem unramified_radicals {M : Type} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M)
    (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤)
    {p : ℕ} (hp : p.Prime) (odd : 2 < p) (coprime : ∀ q ∈ T, ¬ p ∣ q)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.ramificationIdx ℤ = 1 := by
  classical
  let : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators
    (Set.range r) gen (by
      rintro x ⟨q,rfl⟩
      exact ⟨q.val, by simpa using sq q⟩)
  let pI := Ideal.span {(p : ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nz
  let := Ring.HasFiniteQuotients.finiteQuotient nz
  let : Finite pI.ResidueField := Finite.of_surjective
    (algebraMap (ℤ ⧸ pI) pI.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective pI z
      exact ⟨algebraMap ℤ (ℤ ⧸ pI) x, (IsScalarTower.algebraMap_apply ℤ (ℤ ⧸ pI) _ x).symm⟩)
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx pI P Gal(M/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/ℚ)) pI P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => Subtype.ext ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro x ⟨q,rfl⟩
  change σ.val (r q) = r q
  have hs : (σ.val (r q))^2 = (r q)^2 := by rw [← map_pow, sq, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  have hi : IsIntegral ℤ (r q) := by
    refine ⟨(X^2 - C (q.val : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [sq]
  let y : 𝓞 M := ⟨r q, hi⟩
  have hy : y^2 = (q.val : 𝓞 M) := by ext; exact sq q
  have neg : σ.val • y = -y := by
    apply Subtype.ext
    exact (algebraMap_galRestrict_apply ℤ σ.val y).trans h
  have hm : σ.val • y - y ∈ P := σ.property y
  rw [neg] at hm
  have hm' := P.mul_mem_left (-y) hm
  rw [show -y * (-y - y) = 2 * y^2 by ring, hy] at hm'
  have hd : ((2 * q.val : ℕ) : ℤ) ∈ pI :=
    (Ideal.mem_of_liesOver P pI _).mpr (by simpa using hm')
  have dvd := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hd)
  exact False.elim (coprime _ q.property ((hp.dvd_mul.mp dvd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) odd)))

end SawinUniform

namespace SawinDegree
open NumberField Polynomial
open scoped NumberField

theorem sqrt_forces_ramification {K : Type} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) {x : K} (hx : x^2 = q) :
    ∃ P ∈ (Ideal.span {(q:ℤ)}).primesOver (𝓞 K), 2 ≤ P.ramificationIdx ℤ := by
  let I := Ideal.span {(q:ℤ)}
  have ip : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  let : I.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : I ≠ ⊥ := by simp [I, hq.ne_zero]
  let : I.IsMaximal := (inferInstance : I.IsPrime).isMaximal nz
  obtain ⟨P,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let : P.IsPrime := hm.isPrime
  refine ⟨P,⟨inferInstance,hl⟩,?_⟩
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hx]
  let y : 𝓞 K := ⟨x,hi⟩
  have hy : y^2 = (q : 𝓞 K) := by ext; exact hx
  have hmem : y^2 ∈ P := by
    rw [hy]
    simpa using (Ideal.mem_of_liesOver P I (q:ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hyP : y ∈ P := (inferInstance : P.IsPrime).mem_of_pow_mem 2 hmem
  have hmap : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot nz
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P hmap]
  have hn : ¬ IsUnit P := by
    rw [Ideal.isUnit_iff]
    exact (inferInstance : P.IsPrime).ne_top
  apply (FiniteMultiplicity.of_not_isUnit hn hmap).pow_dvd_iff_le_multiplicity.mp
  rw [Ideal.dvd_iff_le]
  unfold I
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa [hy] using (Ideal.pow_mem_pow hyP 2)

end SawinDegree
namespace OMA.SawinH1

open NumberField Polynomial
open scoped NumberField

private def HasField (L : List ℕ) (D : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
    (r : {q : ℕ // q ∈ L} → K),
    (∀ q, (r q) ^ 2 = (q.val : K)) ∧
    Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
    Module.finrank ℚ K = 2^L.length ∧
    (discr K).natAbs ^ 2 ≤ D ^ Module.finrank ℚ K ∧
    ∀ p : ℕ, p.Prime → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.ramificationIdx ℤ ≤ if p = 2 ∨ p ∈ L then 2 else 1

private lemma adjoin_of_not_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have hprime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K hprime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private lemma derivative_mem_int {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (primitive : Algebra.adjoin ℚ {(x : K)} = ⊤)
    (f : ℤ[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal ℤ (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma derivative_mem {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma not_sq_three_rat : ∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x := by
  intro x hx
  have hsq : IsSquare ((3 : ℕ) : ℚ) := ⟨x, by rw [← pow_two, Nat.cast_ofNat]; linear_combination -hx⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  exact (by decide : Nat.Prime 3).not_isSquare hsq

private lemma totallyReal_quadraticAlgebra (K : Type) [Field K] [IsTotallyReal K] (q : ℕ)
    [Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x)] :
    IsTotallyReal (QuadraticAlgebra K (q : K) 0) := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let φK : K →+* ℂ := φ.comp (algebraMap K (QuadraticAlgebra K (q : K) 0))
  have hK : ∀ t : K, starRingEnd ℂ (φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t)) =
      φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t) := fun t => by
    have hr := NumberField.ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal φK)
    exact RingHom.congr_fun hr t
  let c : ℂ := φ QuadraticAlgebra.omega
  have hc2 : c ^ 2 = (q : ℂ) := by
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 =
        algebraMap K (QuadraticAlgebra K (q : K) 0) (q : K) := by
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simpa [c, map_pow, map_natCast] using congrArg φ hω
  have hc_im : c.im = 0 := by
    have hre : c.re * c.re - c.im * c.im = (q : ℝ) := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hc2
    have him : c.re * c.im + c.im * c.re = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hc2
    have him2 : c.re = 0 ∨ c.im = 0 := mul_eq_zero.mp (by linarith)
    rcases him2 with hre0 | him0
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hcim2 : c.im * c.im = 0 := by nlinarith [mul_self_nonneg c.im]
      exact mul_self_eq_zero.mp hcim2
    · exact him0
  have hconj_c : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr hc_im
  refine RingHom.ext fun z => ?_
  change starRingEnd ℂ (φ z) = φ z
  rcases z with ⟨x, y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  simp only [map_add, map_mul, hK, show starRingEnd ℂ (φ QuadraticAlgebra.omega) =
    φ QuadraticAlgebra.omega from hconj_c]

private lemma two_le_ramificationIdx_of_mem_sq {M : Type} [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hmem : (p : 𝓞 M) ∈ P ^ 2) :
    2 ≤ P.ramificationIdx ℤ := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : pI.map (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    simp [pI, Ideal.map_span]
  have hpI : pI.map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  have hP0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow (by decide), Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hp0 hmem
  have hdvd : P ^ 2 ∣ pI.map (algebraMap ℤ (𝓞 M)) := by
    rw [Ideal.dvd_iff_le, hmap]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hem := pow_dvd_iff_le_emultiplicity.mp hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hpI,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pI P hpI] at hem
  exact Nat.cast_le.mp hem

private lemma ramificationIdx_le_two_int {L : Type} [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 2)
    (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx ℤ ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx ℤ ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P ℤ)
  have hle2 : Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma ramificationIdx_le_two_tower {F L : Type} [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] (hdeg : Module.finrank F L = 2)
    (p : Ideal (𝓞 F)) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (𝓞 F) ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx (𝓞 F) ≤ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P (𝓞 F))
  have hle2 : Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma hasField_base : HasField [3] 12 := by
  classical
  haveI : Fact (∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x) := ⟨not_sq_three_rat⟩
  let K₁ := QuadraticAlgebra ℚ (3 : ℚ) 0
  letI : Field K₁ := inferInstanceAs (Field (QuadraticAlgebra ℚ (3 : ℚ) 0))
  letI : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  letI : IsTotallyReal K₁ := totallyReal_quadraticAlgebra ℚ 3
  have hdeg : Module.finrank ℚ K₁ = 2 := QuadraticAlgebra.finrank_eq_two (3 : ℚ) 0
  let ω : K₁ := QuadraticAlgebra.omega
  have hω : ω ^ 2 = (3 : K₁) := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (3 : ℚ) 0) ^ 2 = 3
    simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  let r : {q : ℕ // q ∈ ([3] : List ℕ)} → K₁ := fun _ => ω
  have hr : ∀ q, (r q) ^ 2 = (q.val : K₁) := by
    intro q
    have hq3 : q.val = 3 := by simpa using q.2
    rw [hq3]
    exact hω
  have hgenω : Algebra.adjoin ℚ ({ω} : Set K₁) = ⊤ := by
    apply top_unique
    rintro ⟨x, y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin ℚ ({ω} : Set K₁)).add_mem
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).algebraMap_mem _)
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).smul_mem
        (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hgen : Algebra.adjoin ℚ (Set.range r) = ⊤ := by
    have hrange : Set.range r = ({ω} : Set K₁) := by
      ext z
      simp [r]
    rw [hrange]
    exact hgenω
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hω]
  let ω_int : 𝓞 K₁ := ⟨ω, hω_int⟩
  have hω_int_sq : ω_int ^ 2 = (3 : 𝓞 K₁) := Subtype.ext hω
  have hder : 2 * ω_int ∈ differentIdeal ℤ (𝓞 K₁) := by
    have h := derivative_mem_int ω_int hgenω (X ^ 2 - C 3) (by simp [hω_int_sq, map_ofNat])
    simpa [derivative_pow, map_ofNat] using h
  have hdvd : (differentIdeal ℤ (𝓞 K₁)).absNorm ∣ (Ideal.span {2 * ω_int}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hder)
  have hsq : (discr K₁).natAbs ^ 2 ≤ 12 ^ Module.finrank ℚ K₁ := by
    have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
    have h12 : (2 * ω_int) ^ 2 = ((12 : ℕ) : 𝓞 K₁) := by
      calc (2 * ω_int) ^ 2 = 4 * ω_int ^ 2 := by ring
      _ = 4 * (3 : 𝓞 K₁) := by rw [hω_int_sq]
      _ = ((12 : ℕ) : 𝓞 K₁) := by rw [Nat.cast_ofNat]; norm_num
    have hnorm_sq : (Ideal.span {2 * ω_int}).absNorm ^ 2 = 12 ^ Module.finrank ℚ K₁ := by
      rw [← map_pow, Ideal.span_singleton_pow, h12, Ideal.absNorm_span_natCast,
        ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K₁) K₁]
    rw [hnorm_sq, NumberField.absNorm_differentIdeal K₁ (𝓞 K₁)] at hdvd2
    exact Nat.le_of_dvd (pow_pos (by decide) _) hdvd2
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, r, hr, hgen, hdeg, hsq, ?_⟩
  intro p hp P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  split_ifs with hcond
  · have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    exact ramificationIdx_le_two_int hdeg (Ideal.span {(p : ℤ)}) P
  · have hp2 : p ≠ 2 := fun h => hcond (Or.inl h)
    have hp3 : p ≠ 3 := fun h => hcond (Or.inr (by simp [h]))
    have hnotmem : 2 * ω_int ∉ P := by
      intro hmem
      have h12P : ((12 : ℤ) : 𝓞 K₁) ∈ P := by
        have h12eq : ((12 : ℤ) : 𝓞 K₁) = (2 * ω_int) ^ 2 := by
          calc ((12 : ℤ) : 𝓞 K₁) = 4 * (3 : 𝓞 K₁) := by norm_num
          _ = 4 * ω_int ^ 2 := by rw [hω_int_sq]
          _ = (2 * ω_int) ^ 2 := by ring
        rw [h12eq, pow_two]
        exact P.mul_mem_left _ hmem
      have hcomap : (12 : ℤ) ∈ P.under ℤ := h12P
      rw [← Ideal.over_def P (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
      have hpdvd : p ∣ 12 := Int.ofNat_dvd.mp hcomap
      have : p = 2 ∨ p = 3 := by
        have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> simp_all <;> contradiction
      rcases this with rfl | rfl <;> contradiction
    have hndvd : ¬ P ∣ differentIdeal ℤ (𝓞 K₁) := by
      intro hd
      exact hnotmem ((Ideal.dvd_iff_le.mp hd) hder)
    have hunram : Algebra.IsUnramifiedAt ℤ P := not_dvd_differentIdeal_iff.mp hndvd
    exact le_of_eq (Ideal.ramificationIdx_eq_one P ℤ)

private lemma hasField_cons {L : List ℕ} {D q : ℕ}
    (h3 : 3 ∈ L) (hq : q.Prime) (hq2 : q ≠ 2) (hqL : q ∉ L)
    (h : HasField L D) : HasField (q :: L) (D * q) := by
  classical
  rcases h with ⟨K, _, _, _, r, hr, hgen, degree, hD, hram⟩
  by_cases hsq : ∃ x : K, x ^ 2 = (q : K)
  · rcases hsq with ⟨x, hx⟩
    obtain ⟨P,hP,ge⟩ := SawinDegree.sqrt_forces_ramification hq hx
    have le := hram q hq P hP
    rw [if_neg (not_or.mpr ⟨hq2,hqL⟩)] at le
    omega
  · haveI : Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x) :=
      ⟨by simpa only [zero_mul, add_zero] using fun x hx => hsq ⟨x, hx⟩⟩
    let K' := QuadraticAlgebra K (q : K) 0
    letI : Field K' := inferInstanceAs (Field (QuadraticAlgebra K (q : K) 0))
    letI : NumberField K' := NumberField.of_module_finite K K'
    letI : IsTotallyReal K' := totallyReal_quadraticAlgebra K q
    have hdeg : Module.finrank K K' = 2 := QuadraticAlgebra.finrank_eq_two (q : K) 0
    let ω : K' := QuadraticAlgebra.omega
    have hω : ω ^ 2 = (q : K') := by
      change (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 = (q : K')
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    have hqK'_ne : (q : K') ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hω_ne : ω ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hω
      exact hqK'_ne hω.symm
    let σ : K' ≃ₐ[K] K' :=
      { toFun := star
        invFun := star
        left_inv := star_involutive
        right_inv := star_involutive
        map_mul' := fun x y => by rw [star_mul, mul_comm]
        map_add' := star_add
        commutes' := fun t => by
          change star (⟨t, 0⟩ : QuadraticAlgebra K (q : K) 0) = ⟨t, 0⟩
          simp }
    have hσω : σ ω = -ω := by
      change star (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) =
        -QuadraticAlgebra.omega
      apply QuadraticAlgebra.ext <;> simp
    let r' : {n : ℕ // n ∈ q :: L} → K' := fun n =>
      if hn : n.val = q then ω
      else algebraMap K K' (r ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩)
    have hr' : ∀ n, (r' n) ^ 2 = (n.val : K') := by
      intro n
      by_cases hn : n.val = q
      · simp only [r', dif_pos hn, hn, hω]
      · simp only [r', dif_neg hn, ← map_pow, hr, map_natCast]
    have hgen' : Algebra.adjoin ℚ (Set.range r') = ⊤ := by
      have hω_mem : ω ∈ Algebra.adjoin ℚ (Set.range r') := by
        have hreq : r' ⟨q, List.mem_cons_self⟩ = ω := dif_pos rfl
        exact hreq ▸ Algebra.subset_adjoin ⟨⟨q, List.mem_cons_self⟩, rfl⟩
      have hK_mem : ∀ z : K, algebraMap K K' z ∈ Algebra.adjoin ℚ (Set.range r') := by
        let S' : Subalgebra ℚ K :=
          (Algebra.adjoin ℚ (Set.range r')).comap (IsScalarTower.toAlgHom ℚ K K')
        have hsub : Algebra.adjoin ℚ (Set.range r) ≤ S' := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨p, rfl⟩
          change algebraMap K K' (r p) ∈ Algebra.adjoin ℚ (Set.range r')
          have hpne : p.val ≠ q := fun he => hqL (he ▸ p.2)
          have hreq : r' ⟨p.val, List.mem_cons_of_mem q p.2⟩ = algebraMap K K' (r p) := by
            simp only [r', dif_neg hpne]
          exact hreq ▸ Algebra.subset_adjoin ⟨⟨p.val, List.mem_cons_of_mem q p.2⟩, rfl⟩
        rw [hgen] at hsub
        intro z
        exact hsub trivial
      refine top_unique fun z _ => ?_
      rcases z with ⟨x, y⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
      exact Subalgebra.add_mem _ (hK_mem x) (Subalgebra.mul_mem _ (hK_mem y) hω_mem)
    have hω_int_prop : IsIntegral ℤ ω := by
      refine ⟨(X ^ 2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
      simp [hω]
    let ω_int : 𝓞 K' := ⟨ω, hω_int_prop⟩
    have hω_int_sq : ω_int ^ 2 = (q : 𝓞 K') := Subtype.ext hω
    have hω_diff : ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
        have := hq.eq_two_or_odd
        omega
      rcases hmod with hq1 | hq3
      · let k : ℕ := q / 4
        have hk : q = 4 * k + 1 := by omega
        let u : K' := (1 + ω) / 2
        have hu : u ^ 2 = u + (k : K') := by
          have hqK : (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          dsimp [u]
          linear_combination (hω + hqK) / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ u = u := he
          dsimp [u] at he'
          simp only [map_div₀, map_add, map_one, hσω, map_ofNat] at he'
          linear_combination -he'
        have hder := derivative_mem (F := K) (K := K') u_int hu_prim
          (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
        have hder' : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          simpa [derivative_pow, map_ofNat] using hder
        have hωeq : 2 * u_int - 1 = ω_int := by
          apply RingOfIntegers.ext
          simp only [map_sub, map_mul, map_ofNat, map_one]
          change 2 * u - 1 = ω
          dsimp [u]
          ring
        rwa [hωeq] at hder'
      · let k : ℕ := (3 * q) / 4
        have hk : 3 * q = 4 * k + 1 := by omega
        have hω_prim : Algebra.adjoin K {(ω_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ ω = ω := he
          rw [hσω] at he'
          linear_combination -he' / 2
        have hderω : 2 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') ω_int hω_prim
            (X ^ 2 - C (q : 𝓞 K)) (by simp [hω_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        let a : K := r ⟨3, h3⟩
        have ha : a ^ 2 = (3 : K) := hr ⟨3, h3⟩
        let t : K' := algebraMap K K' a
        have ht : t ^ 2 = (3 : K') := by
          simpa only [t, map_pow, map_ofNat] using congrArg (algebraMap K K') ha
        have ht_ne : t ≠ 0 := by
          intro hz
          rw [hz] at ht
          norm_num at ht
        have ht_int_prop : IsIntegral ℤ t := by
          refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
          simp [ht]
        let t_int : 𝓞 K' := ⟨t, ht_int_prop⟩
        have ht_int_sq : t_int ^ 2 = (3 : 𝓞 K') := Subtype.ext ht
        let u : K' := (1 + t * ω) / 2
        have htw2 : (t * ω) ^ 2 = 4 * (k : K') + 1 := by
          have h3q : (3 : K') * (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          calc (t * ω) ^ 2 = t ^ 2 * ω ^ 2 := by ring
          _ = 3 * (q : K') := by rw [ht, hω]
          _ = 4 * (k : K') + 1 := h3q
        have hu : u ^ 2 = u + (k : K') := by
          dsimp [u]
          linear_combination htw2 / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply mul_ne_zero ht_ne hω_ne
          have he' : σ u = u := he
          dsimp [u, t] at he' ⊢
          simp only [map_div₀, map_add, map_one, map_mul, hσω, AlgEquiv.commutes, map_ofNat] at he'
          linear_combination -he'
        have hderu : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') u_int hu_prim
            (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        have htw_mem : t_int * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have heq : 2 * u_int - 1 = t_int * ω_int := by
            apply RingOfIntegers.ext
            simp only [map_sub, map_mul, map_ofNat, map_one]
            change 2 * u - 1 = t * ω
            dsimp [u]
            ring
          rwa [heq] at hderu
        have h3ω : 3 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have hmul := (differentIdeal (𝓞 K) (𝓞 K')).mul_mem_left t_int htw_mem
          have heq : t_int * (t_int * ω_int) = 3 * ω_int := by
            calc t_int * (t_int * ω_int) = t_int ^ 2 * ω_int := by ring
            _ = 3 * ω_int := by rw [ht_int_sq]
          rwa [heq] at hmul
        have heq1 : 3 * ω_int - 2 * ω_int = ω_int := by ring
        rw [← heq1]
        exact (differentIdeal (𝓞 K) (𝓞 K')).sub_mem h3ω hderω
    have hdiff_bound : (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 ≤ q ^ Module.finrank ℚ K' := by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hω_diff)
      have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
      have hnorm_sq : (Ideal.span {ω_int}).absNorm ^ 2 = q ^ Module.finrank ℚ K' := by
        rw [← map_pow, Ideal.span_singleton_pow, hω_int_sq, Ideal.absNorm_span_natCast,
          ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K') K']
      rw [hnorm_sq] at hdvd2
      exact Nat.le_of_dvd (pow_pos hq.pos _) hdvd2
    have hD' : (discr K').natAbs ^ 2 ≤ (D * q) ^ Module.finrank ℚ K' := by
      have hdisc := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) K' (𝓞 K')
      have hfin : Module.finrank ℚ K' = 2 * Module.finrank ℚ K := by
        rw [← Module.finrank_mul_finrank ℚ K K', hdeg, mul_comm]
      calc (discr K').natAbs ^ 2
          = (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 * ((discr K).natAbs ^ 2) ^ 2 := by
            rw [hdisc, hdeg]; ring
      _ ≤ q ^ Module.finrank ℚ K' * (D ^ Module.finrank ℚ K) ^ 2 :=
            Nat.mul_le_mul hdiff_bound (Nat.pow_le_pow_left hD 2)
      _ = q ^ (2 * Module.finrank ℚ K) * D ^ (2 * Module.finrank ℚ K) := by
            rw [hfin, ← pow_mul, mul_comm (Module.finrank ℚ K) 2]
      _ = (D * q) ^ (2 * Module.finrank ℚ K) := by
            rw [mul_pow, mul_comm (q ^ _)]
      _ = (D * q) ^ Module.finrank ℚ K' := by rw [hfin]
    have degree' : Module.finrank ℚ K' = 2^(q :: L).length := by
      rw [← Module.finrank_mul_finrank ℚ K K', hdeg, degree, List.length_cons, pow_succ]
    refine ⟨K', inferInstance, inferInstance, inferInstance, r', hr', hgen', degree', hD', ?_⟩
    intro p hp P' hP'
    letI : P'.IsPrime := hP'.1
    letI : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
    let P := P'.under (𝓞 K)
    letI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P (Ideal.span {(p : ℤ)})
    haveI : P.IsPrime := Ideal.isPrime_of_liesOver P' P
    have hP_bound := hram p hp P ⟨inferInstance, inferInstance⟩
    have htower := Ideal.ramificationIdx_tower (R := ℤ) P P'
    by_cases hpq : p = q
    · have hpq2 : ¬ (p = 2 ∨ p ∈ L) := by
        rw [hpq]
        exact not_or.mpr ⟨hq2, hqL⟩
      rw [if_neg hpq2] at hP_bound
      have hloc : P'.ramificationIdx (𝓞 K) ≤ 2 :=
        ramificationIdx_le_two_tower hdeg P P'
      have hcond : p = 2 ∨ p ∈ q :: L := Or.inr (hpq ▸ List.mem_cons_self)
      rw [if_pos hcond, htower]
      nlinarith
    · have hnotmem : ω_int ∉ P' := by
        intro hmem
        have hqP : ((q : ℤ) : 𝓞 K') ∈ P' := by
          have hqeq : ((q : ℤ) : 𝓞 K') = ω_int ^ 2 := by
            simpa using hω_int_sq.symm
          rw [hqeq, pow_two]
          exact P'.mul_mem_left _ hmem
        have hcomap : (q : ℤ) ∈ P'.under ℤ := hqP
        rw [← Ideal.over_def P' (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
        have hpdvd : p ∣ q := Int.ofNat_dvd.mp hcomap
        exact hpq ((Nat.dvd_prime hq).mp hpdvd |>.resolve_left hp.ne_one)
      have hndvd : ¬ P' ∣ differentIdeal (𝓞 K) (𝓞 K') := by
        intro hd
        exact hnotmem ((Ideal.dvd_iff_le.mp hd) hω_diff)
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) P' := not_dvd_differentIdeal_iff.mp hndvd
      have he1 : P'.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one P' (𝓞 K)
      rw [htower, he1, mul_one]
      refine hP_bound.trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · simp_all
      · exact by decide
      · exact le_rfl

private lemma hasField_append : ∀ (qs L : List ℕ) (D : ℕ),
    3 ∈ L → (∀ q ∈ qs, q.Prime ∧ q ≠ 2 ∧ q ∉ L) → qs.Nodup →
    HasField L D → HasField (qs ++ L) (D * qs.prod)
  | [], _, D, _, _, _, h => by simpa using h
  | q :: rest, L, D, h3, hprops, hnodup, h => by
    rw [List.nodup_cons] at hnodup
    have hrest : HasField (rest ++ L) (D * rest.prod) :=
      hasField_append rest L D h3
        (fun x hx => hprops x (List.mem_cons_of_mem q hx)) hnodup.2 h
    have hq_prop := hprops q List.mem_cons_self
    have h3' : 3 ∈ rest ++ L := List.mem_append_right rest h3
    have hq_not : q ∉ rest ++ L := by
      rw [List.mem_append]
      exact not_or.mpr ⟨hnodup.1, hq_prop.2.2⟩
    have hcons := hasField_cons h3' hq_prop.1 hq_prop.2.1 hq_not hrest
    simpa only [List.cons_append, List.prod_cons, show (D * rest.prod) * q = D * (q * rest.prod) by ring]
      using hcons

end OMA.SawinH1

open NumberField OMA.SawinH1 SawinUniform
open scoped NumberField

theorem OMA.r3base : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H2 := by
  intro L S nodup props bound bigger
  obtain ⟨M, fM, nM, tM, r, sq, gen, degree, disc, _⟩ :=
    hasField_append L [3] 12 (by decide) (by
      intro q hq
      obtain ⟨pr,ne2,ne3⟩ := props q hq
      exact ⟨pr,ne2,by simpa using ne3⟩) nodup hasField_base
  refine ⟨M,fM,nM,tM,r,sq,gen,degree,?_,?_⟩
  · have hnat := disc.trans (Nat.pow_le_pow_left bound (Module.finrank ℚ M))
    have hr : ((discr M).natAbs : ℝ)^2 ≤ ((2:ℝ)^254)^Module.finrank ℚ M := by
      exact_mod_cast hnat
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← pow_mul (2:ℝ) 254, show 254 * Module.finrank ℚ M =
      127 * (Module.finrank ℚ M * 2) by ring, pow_mul, pow_mul] at hr
    exact hr
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    obtain ⟨pr,large,small⟩ := bigger p hp
    refine ⟨unramified_radicals r sq gen pr (by omega) ?_ P,
      OMA.SawinLocal.radical_generated_inertia r sq gen pr P⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Nat.not_dvd_of_pos_of_lt (props q h).1.pos (small q h)
    · have e : q = 3 := List.mem_singleton.mp h
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
end

section
/-!
# The finite estimate for the 376-prime certificate

The lattice and ideal-family constructions come from the project's R1.H1
and R1.H4 proofs. The former credits @mattdorman (PR 416). The splitting
argument specializes @rautej1's proof to primes 1 mod 4. The ideal tuple
injection is from @KSchonberg (PR 166358). The equal-norm argument adapts
R1.H3.R1.H1, using the whole class group instead of a relative norm kernel.
No analytic residue input is used.
-/
section Lattice

/-! Step H1 of the reduction of Sawin explicit exponent: Sawin Lemma 2 (lattice geometry of unit
distances). H1 is exactly the statement of Erdos90.sawin_lattice_reduction, whose proof was merged
in this repository by mattdorman (PR 416); that proof is reused verbatim below (only its final
theorem is renamed) and applied to the step.
-/

open MeasureTheory
open scoped EuclideanGeometry

section OMASawin

lemma oma_nontrivial_euclid {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), fun h => ?_⟩⟩
  have hi : (0 : ℝ) = 1 := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  norm_num at hi

lemma oma_vol_ball {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin (2 * d)))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ (2 * d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  have := oma_nontrivial_euclid hd
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r,
    Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

lemma oma_vol_unit_ball_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
    (ne_of_lt measure_ball_lt_top)

lemma oma_lattice_finset_card_bound {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r)
    (T : Finset Λ)
    (hT : ∀ v ∈ T, (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r) :
    (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := oma_vol_unit_ball_pos d
  have hρ2 : 0 < ρ / 2 := by linarith
  have hdisj : (T : Set Λ).PairwiseDisjoint
      (fun v : Λ => Metric.ball (v : E) (ρ / 2)) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    apply Metric.ball_disjoint_ball
    have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.2 hne
    have hnorm := hΛ (v₁ - v₂) hsub_ne
    rw [dist_eq_norm]
    have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
    linarith [hcoe ▸ hnorm]
  have hsub_big : (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ⊆ Metric.ball w (r + ρ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨v, hvT, hzv⟩
    have hvw : dist (v : E) w < r := Metric.mem_ball.1 (hT v hvT)
    have hzv' : dist z (v : E) < ρ / 2 := Metric.mem_ball.1 hzv
    rw [Metric.mem_ball]
    linarith [dist_triangle z (v : E) w]
  have hmeas_union : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) =
      ∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) := by
    refine measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) ?_
    intro _ _; exact ne_of_lt measure_ball_lt_top
  have hmono : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ≤
      volume.real (Metric.ball w (r + ρ / 2)) :=
    measureReal_mono hsub_big (ne_of_lt measure_ball_lt_top)
  rw [hmeas_union, oma_vol_ball hd w (by positivity)] at hmono
  have hsum_eq : (∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2))) =
      (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hconst : ∀ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) =
        (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
      fun v _ => oma_vol_ball hd (v : E) (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hmono
  have hpos_denom : 0 < (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
  have hle1 : (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
      (2 * r / ρ + 1) ^ (2 * d) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hbase : r + ρ / 2 = (2 * r / ρ + 1) * (ρ / 2) := by field_simp
    rw [hbase, mul_pow] at hmono
    linarith
  exact le_of_mul_le_mul_right hle1 hpos_denom

lemma oma_lattice_ball_finite {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) :
    {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Finite := by
  by_contra hinf
  have hinf' : {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Infinite := hinf
  set B := (2 * r / ρ + 1) ^ (2 * d)
  have hB_nonneg : 0 ≤ B := by positivity
  obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (Nat.floor B + 1)
  have hle := oma_lattice_finset_card_bound hd hρ hΛ w hr T (fun v hv => hTsub hv)
  have hgt : B < (T.card : ℝ) := by
    rw [hTcard]
    push_cast
    exact Nat.lt_floor_add_one B
  linarith

noncomputable def omaLatBall {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) : Finset Λ :=
  (oma_lattice_ball_finite hd hρ hΛ w hr).toFinset

lemma mem_omaLatBall {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    {w : EuclideanSpace ℝ (Fin (2 * d))} {r : ℝ} (hr : 0 < r) {v : Λ} :
    v ∈ omaLatBall hd Λ hρ hΛ w hr ↔
      (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r := by
  simp [omaLatBall]

lemma oma_ordered_unit_le_two_unitDistNum (U : Finset ℝ²) :
    (U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)).card ≤
      2 * unitDistNum U := by
  classical
  let F_ord := U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)
  let F_sym := U.sym2.filter (fun q : Sym2 ℝ² => dist q.out.1 q.out.2 = 1)
  have hsub : F_ord ⊆ F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²))) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hp_off, hp_dist⟩
    rcases Finset.mem_offDiag.1 hp_off with ⟨hp1, hp2, _⟩
    let q : Sym2 ℝ² := s(p.1, p.2)
    have hq_sym2 : q ∈ U.sym2 := by
      rw [Finset.mem_sym2_iff]
      intro a ha
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
    have hq_out_eq : s(q.out.1, q.out.2) = s(p.1, p.2) := Quot.out_eq q
    have hcases := Sym2.eq_iff.1 hq_out_eq
    have hq_dist : dist q.out.1 q.out.2 = 1 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hp_dist
      · rw [h1, h2, dist_comm]; exact hp_dist
    have hqF : q ∈ F_sym := Finset.mem_filter.2 ⟨hq_sym2, hq_dist⟩
    refine Finset.mem_biUnion.2 ⟨q, hqF, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1.symm h2.symm
    · right; exact Prod.ext h2.symm h1.symm
  have hcard1 : F_ord.card ≤ (F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)))).card :=
    Finset.card_le_card hsub
  have hcard2 : (F_sym.biUnion (fun q => ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)))).card ≤
      ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)).card :=
    Finset.card_biUnion_le
  have hcard3 : ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (ℝ² × ℝ²)).card ≤ ∑ _q ∈ F_sym, 2 := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hsym_eq : F_sym.card = unitDistNum U := rfl
  simp only [Finset.sum_const, smul_eq_mul] at hcard3
  dsimp [F_ord] at hcard1
  rw [hsym_eq] at hcard3
  linarith

lemma oma_integrableOn_ind {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))}
    (hs : volume s ≠ ⊤) (ht : MeasurableSet t) :
    IntegrableOn (t.indicator (fun _ => (1 : ℝ))) s volume :=
  (integrableOn_const (C := (1 : ℝ)) hs (by simp)).indicator ht

lemma oma_setIntegral_ball_indicator {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n)))
    (ht : MeasurableSet t) :
    ∫ x in s, t.indicator (fun _ => (1 : ℝ)) x = volume.real (s ∩ t) := by
  rw [setIntegral_indicator ht, setIntegral_const, smul_eq_mul, mul_one]

lemma oma_exp_beats_poly {α A B : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (D : ℕ)
    (hle : ∀ k : ℕ, (1 + α) ^ k ≤ (A * (k : ℝ) + B) ^ D) : False := by
  set C := A * ((D + 1 : ℕ) : ℝ) + B + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt (max 1 ((C / α) ^ D / α))
  have hm_ge1 : (1 : ℝ) < (m_nat : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_nat
  have hm_pos : 0 < (m_nat : ℝ) := by linarith
  have hm_thresh : (C / α) ^ D / α < (m_nat : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_nat
  set k := (D + 1) * m_nat
  have hk_cast : (k : ℝ) = ((D + 1 : ℕ) : ℝ) * (m_nat : ℝ) := by dsimp [k]; push_cast; ring
  have h1 := hle k
  have hbern : ((m_nat : ℝ) * α) ^ (D + 1) ≤ (1 + α) ^ k := by
    have hb0 : 1 + (m_nat : ℝ) * α ≤ (1 + α) ^ m_nat :=
      one_add_mul_le_pow (by linarith) m_nat
    have hb1 : (m_nat : ℝ) * α ≤ (1 + α) ^ m_nat := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hb1 (D + 1)
    rwa [← pow_mul, mul_comm m_nat (D + 1)] at hpow
  have hupper : (A * (k : ℝ) + B) ^ D ≤ (C * (m_nat : ℝ)) ^ D := by
    refine pow_le_pow_left₀ (by positivity) ?_ D
    rw [hk_cast]
    dsimp [C]
    nlinarith
  have hcomb : ((m_nat : ℝ) * α) ^ (D + 1) ≤ (C * (m_nat : ℝ)) ^ D :=
    le_trans hbern (le_trans h1 hupper)
  have hpos_mD : 0 < (m_nat : ℝ) ^ D := by positivity
  have hpos_αD : 0 < α ^ D := by positivity
  have hlhs : ((m_nat : ℝ) * α) ^ (D + 1) = ((m_nat : ℝ) * α) * (α ^ D * (m_nat : ℝ) ^ D) := by
    rw [pow_succ]; ring
  have hrhs : (C * (m_nat : ℝ)) ^ D = C ^ D * (m_nat : ℝ) ^ D := by ring
  rw [hlhs, hrhs] at hcomb
  have hcancel_m : ((m_nat : ℝ) * α) * α ^ D ≤ C ^ D :=
    le_of_mul_le_mul_right (by linarith) hpos_mD
  have hstrict : C ^ D < ((m_nat : ℝ) * α) * α ^ D := by
    have hmul1 : (C / α) ^ D < (m_nat : ℝ) * α := (div_lt_iff₀ hα).1 hm_thresh
    have hmul2 := mul_lt_mul_of_pos_right hmul1 hpos_αD
    rwa [div_pow, div_mul_cancel₀ _ (ne_of_gt hpos_αD)] at hmul2
  linarith

end OMASawin

theorem O1SawinH1.lattice : type_of% @Erdos90.sawin_lattice_reduction := by
  intro d hd R hR Λ ρ hρ hΛ π hπ S hS_norm hS_proj
  classical
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hRm1 : 0 < R - 1 := by linarith
  have hR_pos : 0 < R := by linarith
  set c := ((1 : ℝ) - 1 / R) ^ (2 * d)
  have hc_eq : c = ((R - 1) / R) ^ (2 * d) := by
    dsimp [c]; congr 1; field_simp
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hexists_w : ∃ w : E,
      1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card ∧
      c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) := by
    by_contra hno
    push Not at hno
    set K := Nat.floor ((2 * R / ρ + 1) ^ (2 * d))
    have hcard_le_K : ∀ w : E, (omaLatBall hd Λ hρ hΛ w hR_pos).card ≤ K := by
      intro w
      exact Nat.le_floor (oma_lattice_finset_card_bound hd hρ hΛ w hR_pos _
        (fun v hv => (mem_omaLatBall hd hρ hΛ hR_pos).1 hv))
    have hsub_in : ∀ w : E, omaLatBall hd Λ hρ hΛ w hRm1 ⊆ omaLatBall hd Λ hρ hΛ w hR_pos := by
      intro w v hv
      rw [mem_omaLatBall hd hρ hΛ hRm1] at hv
      rw [mem_omaLatBall hd hρ hΛ hR_pos]
      exact Metric.ball_subset_ball (by linarith) hv
    let P : Finset (ℕ × ℕ) :=
      ((Finset.range (K + 1)) ×ˢ (Finset.Icc 1 K)).filter
        (fun ab : ℕ × ℕ => (ab.1 : ℝ) < c * (ab.2 : ℝ))
    have h0_mem_R : (0 : Λ) ∈ omaLatBall hd Λ hρ hΛ 0 hR_pos := by
      rw [mem_omaLatBall hd hρ hΛ hR_pos]; simp [hR_pos]
    have h0_card_ge1 : 1 ≤ (omaLatBall hd Λ hρ hΛ 0 hR_pos).card :=
      Finset.card_pos.2 ⟨0, h0_mem_R⟩
    have hP_nonempty : P.Nonempty := by
      refine ⟨((omaLatBall hd Λ hρ hΛ 0 hRm1).card, (omaLatBall hd Λ hρ hΛ 0 hR_pos).card), ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hno 0 h0_card_ge1⟩
      · have hle := le_trans (Finset.card_le_card (hsub_in 0)) (hcard_le_K 0)
        exact Finset.mem_range.2 (by omega)
      · exact Finset.mem_Icc.2 ⟨h0_card_ge1, hcard_le_K 0⟩
    let gaps : Finset ℝ := P.image (fun ab : ℕ × ℕ => c * (ab.2 : ℝ) - (ab.1 : ℝ))
    have hgaps_ne : gaps.Nonempty := hP_nonempty.image _
    set ε := gaps.min' hgaps_ne
    have hε_pos : 0 < ε := by
      have hmem_min : ε ∈ gaps := Finset.min'_mem gaps hgaps_ne
      obtain ⟨ab, habP, heq⟩ := Finset.mem_image.1 hmem_min
      have hlt := (Finset.mem_filter.1 habP).2
      linarith
    have hgap_all : ∀ w : E,
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
          c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤ 0 := by
      intro w
      by_cases h1 : 1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card
      · linarith [hno w h1]
      · have h0b : (omaLatBall hd Λ hρ hΛ w hR_pos).card = 0 := by omega
        have h0a : (omaLatBall hd Λ hρ hΛ w hRm1).card = 0 := by
          have := Finset.card_le_card (hsub_in w); omega
        simp [h0a, h0b]
    have hgap_neg : ∀ w : E, 1 ≤ (omaLatBall hd Λ hρ hΛ w hR_pos).card →
        ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
          c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) ≤ -ε := by
      intro w h1
      have habP : ((omaLatBall hd Λ hρ hΛ w hRm1).card, (omaLatBall hd Λ hρ hΛ w hR_pos).card) ∈ P := by
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hno w h1⟩
        · have hle := le_trans (Finset.card_le_card (hsub_in w)) (hcard_le_K w)
          exact Finset.mem_range.2 (by omega)
        · exact Finset.mem_Icc.2 ⟨h1, hcard_le_K w⟩
      have hmem_g : c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) -
          ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) ∈ gaps :=
        Finset.mem_image.2 ⟨_, habP, rfl⟩
      have hle_min := Finset.min'_le gaps _ hmem_g
      linarith
    set δ := min (R / 2) (ρ / 2)
    have hδ_pos : 0 < δ := by positivity
    have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := oma_vol_unit_ball_pos d
    set α := ε * δ ^ (2 * d) / (R - 1) ^ (2 * d)
    have hα_pos : 0 < α := by positivity
    have hstep : ∀ {r_in : ℝ} (hr_in : 0 < r_in),
        (1 + α) * ((omaLatBall hd Λ hρ hΛ 0 hr_in).card : ℝ) ≤
          ((omaLatBall hd Λ hρ hΛ 0 (by linarith : 0 < r_in + 2 * R)).card : ℝ) := by
      intro r_in hr_in
      set M := r_in + R
      have hM_pos : 0 < M := by linarith
      have hr_out : 0 < r_in + 2 * R := by linarith
      let G_in := omaLatBall hd Λ hρ hΛ 0 hr_in
      let G_out := omaLatBall hd Λ hρ hΛ 0 hr_out
      have hGin_sub : G_in ⊆ G_out := by
        intro v hv
        rw [mem_omaLatBall hd hρ hΛ hr_in] at hv
        rw [mem_omaLatBall hd hρ hΛ hr_out]
        exact Metric.ball_subset_ball (by linarith) hv
      let BM : Set E := Metric.ball 0 M
      have hBM_meas : MeasurableSet BM := measurableSet_ball
      have hBM_fin : volume BM ≠ ⊤ := ne_of_lt measure_ball_lt_top
      let term : Λ → E → ℝ := fun v w =>
        (Metric.ball (v : E) (R - 1)).indicator (fun _ => (1 : ℝ)) w -
          c * (Metric.ball (v : E) R).indicator (fun _ => (1 : ℝ)) w
      have hterm_int : ∀ v ∈ G_out, IntegrableOn (term v) BM volume := by
        intro v _
        exact (oma_integrableOn_ind hBM_fin measurableSet_ball).sub
          ((oma_integrableOn_ind hBM_fin measurableSet_ball).const_mul c)
      have hpointwise_eq : ∀ w ∈ BM,
          (∑ v ∈ G_out, term v w) =
            ((omaLatBall hd Λ hρ hΛ w hRm1).card : ℝ) -
              c * ((omaLatBall hd Λ hρ hΛ w hR_pos).card : ℝ) := by
        intro w hw
        have hcount : ∀ (r : ℝ) (hr : 0 < r), r ≤ R →
            (∑ v ∈ G_out, (Metric.ball (v : E) r).indicator (fun _ => (1 : ℝ)) w) =
              ((omaLatBall hd Λ hρ hΛ w hr).card : ℝ) := by
          intro r hr hrR
          have hsub_w : omaLatBall hd Λ hρ hΛ w hr ⊆ G_out := by
            intro v hv
            rw [mem_omaLatBall hd hρ hΛ hr] at hv
            rw [mem_omaLatBall hd hρ hΛ hr_out]
            have hvw : dist (v : E) w < r := Metric.mem_ball.1 hv
            have hw0 : dist w 0 < M := Metric.mem_ball.1 hw
            rw [Metric.mem_ball]
            linarith [dist_triangle (v : E) w 0]
          rw [← Finset.sum_subset hsub_w]
          · have h1 : ∀ v ∈ omaLatBall hd Λ hρ hΛ w hr,
                (Metric.ball (v : E) r).indicator (fun _ => (1 : ℝ)) w = 1 := by
              intro v hv
              have hv_ball : w ∈ Metric.ball (v : E) r := by
                rw [Metric.mem_ball, dist_comm]
                exact Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr).1 hv)
              exact Set.indicator_of_mem hv_ball _
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          · intro v _ hv_not
            have hw_not : w ∉ Metric.ball (v : E) r := by
              intro hw_in
              apply hv_not
              rw [mem_omaLatBall hd hρ hΛ hr, Metric.mem_ball, dist_comm]
              exact Metric.mem_ball.1 hw_in
            exact Set.indicator_of_notMem hw_not _
        dsimp [term]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          hcount (R - 1) hRm1 (by linarith), hcount R hR_pos (le_refl R)]
      let Uδ : Set E := ⋃ v ∈ G_in, Metric.ball (v : E) δ
      have hUδ_meas : MeasurableSet Uδ :=
        Finset.measurableSet_biUnion G_in (fun _ _ => measurableSet_ball)
      have hUδ_sub : Uδ ⊆ BM := by
        intro w hw
        simp only [Uδ, Set.mem_iUnion] at hw
        rcases hw with ⟨v, hv_in, hw_v⟩
        have hv0 : dist (v : E) 0 < r_in :=
          Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr_in).1 hv_in)
        have hwv : dist w (v : E) < δ := Metric.mem_ball.1 hw_v
        have hδR : δ ≤ R / 2 := min_le_left _ _
        rw [Metric.mem_ball]
        linarith [dist_triangle w (v : E) 0]
      have hpointwise_upper : ∀ w ∈ BM,
          (∑ v ∈ G_out, term v w) ≤ -ε * Uδ.indicator (fun _ => (1 : ℝ)) w := by
        intro w hw
        rw [hpointwise_eq w hw]
        by_cases hwU : w ∈ Uδ
        · rw [Set.indicator_of_mem hwU, mul_one]
          simp only [Uδ, Set.mem_iUnion] at hwU
          rcases hwU with ⟨v, _, hw_v⟩
          have hv_mem : v ∈ omaLatBall hd Λ hρ hΛ w hR_pos := by
            rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball, dist_comm]
            have hwv : dist w (v : E) < δ := Metric.mem_ball.1 hw_v
            have hδR : δ ≤ R / 2 := min_le_left _ _
            linarith
          exact hgap_neg w (Finset.card_pos.2 ⟨v, hv_mem⟩)
        · rw [Set.indicator_of_notMem hwU, mul_zero]
          exact hgap_all w
      have hint_lhs : IntegrableOn (fun w => ∑ v ∈ G_out, term v w) BM volume :=
        integrable_finsetSum G_out hterm_int
      have hint_rhs : IntegrableOn (fun w => -ε * Uδ.indicator (fun _ => (1 : ℝ)) w) BM volume :=
        (oma_integrableOn_ind hBM_fin hUδ_meas).const_mul (-ε)
      have hint_le := setIntegral_mono_on hint_lhs hint_rhs hBM_meas hpointwise_upper
      have hint_rhs_eval : (∫ w in BM, -ε * Uδ.indicator (fun _ => (1 : ℝ)) w) =
          -(ε * δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) * (G_in.card : ℝ) := by
        rw [MeasureTheory.integral_const_mul, oma_setIntegral_ball_indicator BM Uδ hUδ_meas,
          Set.inter_eq_right.2 hUδ_sub]
        have hdisj : (G_in : Set Λ).PairwiseDisjoint (fun v : Λ => Metric.ball (v : E) δ) := by
          intro v₁ _ v₂ _ hne
          dsimp [Function.onFun]
          apply Metric.ball_disjoint_ball
          have hnorm := hΛ (v₁ - v₂) (sub_ne_zero.2 hne)
          have hδρ : δ ≤ ρ / 2 := min_le_right _ _
          rw [dist_eq_norm]
          have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
          linarith [hcoe ▸ hnorm]
        have hvol_Uδ : volume.real Uδ =
            (G_in.card : ℝ) * (δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
          rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
            (fun _ _ => ne_of_lt measure_ball_lt_top)]
          have hc_vol : ∀ v ∈ G_in, volume.real (Metric.ball (v : E) δ) =
              δ ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
            fun v _ => oma_vol_ball hd (v : E) (le_of_lt hδ_pos)
          rw [Finset.sum_congr rfl hc_vol, Finset.sum_const, nsmul_eq_mul]
        rw [hvol_Uδ]; ring
      have hint_lhs_eval : -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) *
            ((G_out.card : ℝ) - (G_in.card : ℝ)) ≤
          (∫ w in BM, ∑ v ∈ G_out, term v w) := by
        rw [MeasureTheory.integral_finsetSum G_out hterm_int]
        have hterm_val : ∀ v ∈ G_out,
            (∫ w in BM, term v w) =
              volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
                c * volume.real (BM ∩ Metric.ball (v : E) R) := by
          intro v _
          dsimp [term]
          have hi1 : Integrable ((Metric.ball (v : E) (R - 1)).indicator (fun _ => (1 : ℝ)))
              (volume.restrict BM) := oma_integrableOn_ind hBM_fin measurableSet_ball
          have hi2 : Integrable (fun w => c * (Metric.ball (v : E) R).indicator (fun _ => (1 : ℝ)) w)
              (volume.restrict BM) := (oma_integrableOn_ind hBM_fin measurableSet_ball).const_mul c
          rw [MeasureTheory.integral_sub hi1 hi2,
            MeasureTheory.integral_const_mul,
            oma_setIntegral_ball_indicator BM _ measurableSet_ball,
            oma_setIntegral_ball_indicator BM _ measurableSet_ball]
        rw [Finset.sum_congr rfl hterm_val, ← Finset.sum_sdiff hGin_sub]
        have h_in_zero : ∀ v ∈ G_in,
            volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
              c * volume.real (BM ∩ Metric.ball (v : E) R) = 0 := by
          intro v hv
          have hv0 : dist (v : E) 0 < r_in :=
            Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hr_in).1 hv)
          have hsubR : Metric.ball (v : E) R ⊆ BM := by
            intro z hz
            have hzv : dist z (v : E) < R := Metric.mem_ball.1 hz
            rw [Metric.mem_ball]
            linarith [dist_triangle z (v : E) 0]
          have hsubRm1 : Metric.ball (v : E) (R - 1) ⊆ BM :=
            Set.Subset.trans (Metric.ball_subset_ball (by linarith)) hsubR
          have hne_Rpow : R ^ (2 * d) ≠ 0 := ne_of_gt (pow_pos hR_pos (2 * d))
          rw [Set.inter_eq_right.2 hsubRm1, Set.inter_eq_right.2 hsubR,
            oma_vol_ball hd (v : E) (le_of_lt hRm1), oma_vol_ball hd (v : E) (le_of_lt hR_pos),
            hc_eq, div_pow]
          calc (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) -
                (R - 1) ^ (2 * d) / R ^ (2 * d) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1))
            _ = (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) -
                ((R - 1) ^ (2 * d) / R ^ (2 * d) * R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1) := by ring
            _ = 0 := by rw [div_mul_cancel₀ _ hne_Rpow, sub_self]
        rw [Finset.sum_congr rfl h_in_zero, Finset.sum_const_zero, add_zero]
        have h_bd_low : ∀ v ∈ G_out \ G_in,
            -((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
              volume.real (BM ∩ Metric.ball (v : E) (R - 1)) -
                c * volume.real (BM ∩ Metric.ball (v : E) R) := by
          intro v _
          have hnonneg : 0 ≤ volume.real (BM ∩ Metric.ball (v : E) (R - 1)) := measureReal_nonneg
          have hle_R : volume.real (BM ∩ Metric.ball (v : E) R) ≤
              (R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1) := by
            rw [← oma_vol_ball hd (v : E) (le_of_lt hR_pos)]
            exact measureReal_mono Set.inter_subset_right (ne_of_lt measure_ball_lt_top)
          have hcR : c * ((R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1)) =
              (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by
            rw [hc_eq, div_pow]
            field_simp [ne_of_gt (pow_pos hR_pos (2 * d))]
          nlinarith [mul_le_mul_of_nonneg_left hle_R (le_of_lt hc_pos)]
        have hsum_low := Finset.sum_le_sum h_bd_low
        simp only [Finset.sum_const, nsmul_eq_mul] at hsum_low
        have hsdiff_card : ((G_out \ G_in).card : ℝ) = (G_out.card : ℝ) - (G_in.card : ℝ) := by
          have hsd : (G_out \ G_in).card = G_out.card - G_in.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hGin_sub]
          rw [hsd, Nat.cast_sub (Finset.card_le_card hGin_sub)]
        rw [hsdiff_card, mul_comm] at hsum_low
        exact hsum_low
      rw [hint_rhs_eval] at hint_le
      have hcomb := le_trans hint_lhs_eval hint_le
      have hdiv : ε * δ ^ (2 * d) * (G_in.card : ℝ) ≤
          (R - 1) ^ (2 * d) * ((G_out.card : ℝ) - (G_in.card : ℝ)) := by
        nlinarith
      have hRm1_pow : 0 < (R - 1) ^ (2 * d) := by positivity
      have hα_mul : α * (G_in.card : ℝ) ≤ (G_out.card : ℝ) - (G_in.card : ℝ) := by
        dsimp [α]
        rw [div_mul_eq_mul_div, div_le_iff₀ hRm1_pow]
        linarith
      linarith
    have hrk_pos : ∀ k : ℕ, 0 < ((2 * k + 1 : ℕ) : ℝ) * R := fun _ => by positivity
    have hpow_growth : ∀ k : ℕ,
        (1 + α) ^ k ≤ ((omaLatBall hd Λ hρ hΛ 0 (hrk_pos k)).card : ℝ) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Nat.mul_zero, zero_add, Nat.cast_one, one_mul]
        exact_mod_cast h0_card_ge1
      | succ k ih =>
        have hst := hstep (hrk_pos k)
        have hrad_eq : ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R = ((2 * (k + 1) + 1 : ℕ) : ℝ) * R := by
          push_cast; ring
        have hcard_eq : (omaLatBall hd Λ hρ hΛ 0 (by linarith [hrk_pos k] :
              0 < ((2 * k + 1 : ℕ) : ℝ) * R + 2 * R)).card =
            (omaLatBall hd Λ hρ hΛ 0 (hrk_pos (k + 1))).card := by
          congr 1
          ext v
          rw [mem_omaLatBall, mem_omaLatBall, hrad_eq]
        rw [hcard_eq] at hst
        rw [pow_succ, mul_comm ((1 + α) ^ k) (1 + α)]
        exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hst
    refine oma_exp_beats_poly hα_pos (A := 4 * R / ρ) (B := 2 * R / ρ + 1)
      (by positivity) (by positivity) (2 * d) (fun k => ?_)
    have h1 := hpow_growth k
    have h2 := oma_lattice_finset_card_bound hd hρ hΛ 0 (hrk_pos k) _
      (fun v hv => (mem_omaLatBall hd hρ hΛ (hrk_pos k)).1 hv)
    have h3 : (2 * (((2 * k + 1 : ℕ) : ℝ) * R) / ρ + 1) ^ (2 * d) =
        (4 * R / ρ * (k : ℝ) + (2 * R / ρ + 1)) ^ (2 * d) := by
      congr 1; push_cast; field_simp; ring
    linarith [h3]
  obtain ⟨w, hw_pos, hw_ratio⟩ := hexists_w
  let A := omaLatBall hd Λ hρ hΛ w hR_pos
  let A_in := omaLatBall hd Λ hρ hΛ w hRm1
  let U : Finset ℝ² := A.image (fun v : Λ => π v)
  have hU_card : U.card = A.card := Finset.card_image_of_injective A hπ
  refine ⟨U, by rw [hU_card]; exact hw_pos, ?_, ?_⟩
  · rw [hU_card]
    exact oma_lattice_finset_card_bound hd hρ hΛ w hR_pos A
      (fun v hv => (mem_omaLatBall hd hρ hΛ hR_pos).1 hv)
  · have hpairs : A_in.card * S.card ≤
        (U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1)).card := by
      let pairMap : Λ × Λ → ℝ² × ℝ² := fun vs => (π (vs.1 + vs.2), π vs.1)
      have hmaps : ∀ vs ∈ A_in ×ˢ S,
          pairMap vs ∈ U.offDiag.filter (fun p : ℝ² × ℝ² => dist p.1 p.2 = 1) := by
        intro vs hvs
        rcases Finset.mem_product.1 hvs with ⟨hv1_in, hsS⟩
        have hv1_ball : dist (vs.1 : E) w < R - 1 :=
          Metric.mem_ball.1 ((mem_omaLatBall hd hρ hΛ hRm1).1 hv1_in)
        have hs_norm : ‖(vs.2 : E)‖ ≤ 1 := hS_norm vs.2 hsS
        have hv1_A : vs.1 ∈ A := by
          rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball]
          linarith
        have hv2_A : vs.1 + vs.2 ∈ A := by
          rw [mem_omaLatBall hd hρ hΛ hR_pos, Metric.mem_ball, dist_eq_norm]
          have hadd : (((vs.1 + vs.2 : Λ) : E) - w) = ((vs.1 : E) - w) + (vs.2 : E) := by
            push_cast; abel
          rw [hadd]
          have htri := norm_add_le ((vs.1 : E) - w) (vs.2 : E)
          rw [dist_eq_norm] at hv1_ball
          linarith
        have hdist1 : dist (π (vs.1 + vs.2)) (π vs.1) = 1 := by
          rw [dist_eq_norm, map_add, add_sub_cancel_left]
          exact hS_proj vs.2 hsS
        have hne_u : π (vs.1 + vs.2) ≠ π vs.1 := by
          intro heq
          rw [heq, dist_self] at hdist1
          norm_num at hdist1
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨?_, ?_, hne_u⟩, hdist1⟩
        · exact Finset.mem_image.2 ⟨vs.1 + vs.2, hv2_A, rfl⟩
        · exact Finset.mem_image.2 ⟨vs.1, hv1_A, rfl⟩
      have hinj_pair : Set.InjOn pairMap ((A_in ×ˢ S : Finset (Λ × Λ)) : Set (Λ × Λ)) := by
        intro vs1 _ vs2 _ heq
        have heq2 : π vs1.1 = π vs2.1 := congrArg Prod.snd heq
        have hv1 : vs1.1 = vs2.1 := hπ heq2
        have heq1 : π (vs1.1 + vs1.2) = π (vs2.1 + vs2.2) := congrArg Prod.fst heq
        have hv12 : vs1.1 + vs1.2 = vs2.1 + vs2.2 := hπ heq1
        have hv2 : vs1.2 = vs2.2 := add_left_cancel (hv1 ▸ hv12)
        exact Prod.ext hv1 hv2
      have hcard_prod : (A_in ×ˢ S).card = A_in.card * S.card := Finset.card_product A_in S
      rw [← hcard_prod, ← Finset.card_image_of_injOn hinj_pair]
      refine Finset.card_le_card (fun p hp => ?_)
      obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.1 hp
      exact hmaps vs hvs
    have hord_le := oma_ordered_unit_le_two_unitDistNum U
    have hnat_le : A_in.card * S.card ≤ 2 * unitDistNum U := le_trans hpairs hord_le
    have hreal_le : (A_in.card : ℝ) * (S.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
      exact_mod_cast hnat_le
    rw [hU_card]
    calc c * (S.card : ℝ) * (A.card : ℝ)
      _ = (c * (A.card : ℝ)) * (S.card : ℝ) := by ring
      _ ≤ (A_in.card : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hw_ratio (Nat.cast_nonneg _)
      _ ≤ 2 * (unitDistNum U : ℝ) := hreal_le

end Lattice
section Ideals

/-!
# Proof of Sawin `H4` (`Erdos90.erdos_90.variants.sawin_explicit.R1.H4`)

Ideal family construction, CM norm-1 identity on complex embeddings, and Euclidean lattice embedding.
-/

open NumberField EuclideanGeometry
open scoped EuclideanGeometry

namespace H4Proof

private lemma cm_norm_one_embedding_norm
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    {β : K} (hβ : Algebra.norm F β = 1) (φ : K →+* ℂ) : ‖φ β‖ = 1 := by
  classical
  have : IsCMField K := IsCMField.ofCMExtension F K
  let τ : K ≃ₐ[F] K :=
    { toRingEquiv := (IsCMField.complexConj K).toRingEquiv
      commutes' := fun r => by
        change IsCMField.complexConj K
            (algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)) =
          algebraMap (maximalRealSubfield K) K (CMExtension.equivMaximalRealSubfield F K r)
        exact (IsCMField.complexConj K).commutes _ }
  have hτ_ne : τ ≠ 1 := by
    intro h
    apply IsCMField.complexConj_ne_one K
    ext x
    exact congr_arg (fun σ : K ≃ₐ[F] K => σ x) h
  have : IsGalois F K := Algebra.IsQuadraticExtension.isGalois F K
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have huniv : (Finset.univ : Finset (K ≃ₐ[F] K)) = {1, τ} := by
    refine (Finset.eq_univ_of_card {1, τ} ?_).symm
    rw [Finset.card_pair hτ_ne.symm, ← Nat.card_eq_fintype_card, hcard]
  have hprod : algebraMap F K (Algebra.norm F β) = β * IsCMField.complexConj K β := by
    rw [Algebra.norm_eq_prod_automorphisms F β, huniv, Finset.prod_pair hτ_ne.symm]
    rfl
  rw [hβ, map_one] at hprod
  have hφ : φ β * starRingEnd ℂ (φ β) = 1 := by
    have h0 := congr_arg φ hprod.symm
    rwa [map_mul, map_one, IsCMField.complexEmbedding_complexConj] at h0
  have hnorm : ‖φ β‖ * ‖φ β‖ = 1 := by
    have h0 := congr_arg (fun z : ℂ => ‖z‖) hφ
    simpa [norm_mul, Complex.norm_conj] using h0
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [norm_nonneg (φ β)]

private lemma inv_ideal_norm_lower
    (K : Type) [Field K] [NumberField K]
    (J₀ : Ideal (𝓞 K)) (hJ₀ : J₀ ≠ ⊥) (habs_pos : 0 < Ideal.absNorm J₀)
    {x : K} (hx0 : x ≠ 0)
    (hxJ : ∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) :
    (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| := by
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨n, m, hm_nzd, rfl⟩
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm_nzd
  have hmK : algebraMap (𝓞 K) K m ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hn0 : n ≠ 0 := by
    intro h
    apply hx0
    simp [h]
  have hle : Ideal.span {n} * J₀ ≤ Ideal.span {m} := by
    rw [Ideal.mul_le]
    intro r hr a ha
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rcases hxJ a ha with ⟨b, hb⟩
    have hmul : algebraMap (𝓞 K) K (n * a) = algebraMap (𝓞 K) K (m * b) := by
      calc algebraMap (𝓞 K) K (n * a)
          = (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K m) *
              algebraMap (𝓞 K) K a := by rw [map_mul, div_mul_cancel₀ _ hmK]
        _ = algebraMap (𝓞 K) K m *
              (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m * algebraMap (𝓞 K) K a) := by
            ring
        _ = algebraMap (𝓞 K) K (m * b) := by rw [← hb, map_mul]
    have hna : n * a = m * b := (IsFractionRing.injective (𝓞 K) K) hmul
    rw [Ideal.mem_span_singleton]
    refine ⟨c * b, ?_⟩
    calc (n * c) * a = c * (n * a) := by ring
      _ = c * (m * b) := by rw [hna]
      _ = m * (c * b) := by ring
  have hdvd : Ideal.absNorm (Ideal.span {m}) ∣
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [← map_mul]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hnorm_n0 : Algebra.norm ℤ n ≠ 0 := by
    intro h0
    have hq0 : Algebra.norm ℚ (algebraMap (𝓞 K) K n) = 0 := by
      rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
    rw [Algebra.norm_eq_zero_iff] at hq0
    exact hn0 ((IsFractionRing.injective (𝓞 K) K) (by simpa using hq0))
  have hrhs_pos : 0 < Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ := by
    rw [Ideal.absNorm_span_singleton]
    exact Nat.mul_pos (Int.natAbs_pos.mpr hnorm_n0) habs_pos
  have hnat_le : Ideal.absNorm (Ideal.span {m}) ≤
      Ideal.absNorm (Ideal.span {n}) * Ideal.absNorm J₀ :=
    Nat.le_of_dvd hrhs_pos hdvd
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at hnat_le
  have hreal_le : |(Algebra.norm ℤ m : ℝ)| ≤ |(Algebra.norm ℤ n : ℝ)| * (Ideal.absNorm J₀ : ℝ) := by
    have hcast : ((Algebra.norm ℤ m).natAbs : ℝ) ≤
        ((Algebra.norm ℤ n).natAbs : ℝ) * (Ideal.absNorm J₀ : ℝ) := by
      exact_mod_cast hnat_le
    simpa [Nat.cast_natAbs] using hcast
  have hm_norm_ne : Algebra.norm ℚ (algebraMap (𝓞 K) K m) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]
    exact hmK
  have hq_rel : Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) =
      Algebra.norm ℚ (algebraMap (𝓞 K) K n) / Algebra.norm ℚ (algebraMap (𝓞 K) K m) := by
    rw [eq_div_iff hm_norm_ne, ← map_mul, div_mul_cancel₀ _ hmK]
  have hr_eq : (Algebra.norm ℤ m : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int m)
    simpa using h
  have hr_eq_n : (Algebra.norm ℤ n : ℝ) = (Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ) := by
    have h := congr_arg ((↑) : ℚ → ℝ) (Algebra.coe_norm_int n)
    simpa using h
  have hxm_abs : |(Algebra.norm ℚ (algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K m) : ℝ)| =
      |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| /
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [hq_rel, Rat.cast_div, abs_div]
  have hm_abs_pos : 0 < |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hm_norm_ne
  have hJ_pos : (0 : ℝ) < (Ideal.absNorm J₀ : ℝ) := by exact_mod_cast habs_pos
  rw [hr_eq, hr_eq_n] at hreal_le
  rw [hxm_abs, le_div_iff₀ hm_abs_pos]
  calc (Ideal.absNorm J₀ : ℝ)⁻¹ * |(Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℝ)|
      ≤ (Ideal.absNorm J₀ : ℝ)⁻¹ * (|(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| *
          (Ideal.absNorm J₀ : ℝ)) := by gcongr
    _ = |(Algebra.norm ℚ (algebraMap (𝓞 K) K n) : ℝ)| := by
          rw [mul_left_comm, inv_mul_cancel₀ hJ_pos.ne', mul_one]

private noncomputable def idxEquiv (d : ℕ) : Fin d × Fin 2 ≃ Fin (2 * d) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun q := (⟨q.1 / 2, by omega⟩, ⟨q.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨q, hq⟩
    ext
    dsimp
    omega

private lemma h4_aux
    (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hd_pos : 1 ≤ Module.finrank ℚ F)
    (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (C_loss : ℝ)
    (_hC_pos : 0 < C_loss)
    (hSQ : ∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p)
    (hP_hyp : ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2)
    (hH3 : ∀ (L : Finset (Ideal (𝓞 K))),
      L.Nonempty → (∀ J ∈ L, J ≠ ⊥) →
      (∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂) →
      ∃ J₀ ∈ L, ∃ B : Finset K,
        (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
          Algebra.norm F β = 1) ∧
        (L.card : ℝ) ≤ (B.card : ℝ) * C_loss) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F))))
      (ρ : ℝ) (π : Λ →+ ℝ²) (S : Finset Λ),
      0 < ρ ∧
      (∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖) ∧
      Function.Injective π ∧
      (∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖ ≤ 1) ∧
      (∀ v ∈ S, ‖π v‖ = 1) ∧
      ρ⁻¹ ≤ ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) ∧
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((Module.finrank ℚ F : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤
        (S.card : ℝ) * C_loss := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hfin_OF_OK : Module.finrank (𝓞 F) (𝓞 K) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K,
      Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have hfin_Z_OF : Module.finrank ℤ (𝓞 F) = d := by
    exact NumberField.RingOfIntegers.rank F
  have hIp_max : ∀ p : {p // p ∈ S_Q}, (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsMaximal := fun p =>
    have hp : p.1.Prime := (hSQ p.1 p.2).1
    have hne : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp.ne_zero
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)).isMaximal hne
  let Idx := Σ p : {p // p ∈ S_Q}, ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F))
  have h_pair : ∀ x : Idx,
      ∃ (q₁ q₂ : (x.2.1).primesOver (𝓞 K)),
        q₁ ≠ q₂ ∧ (q₁.1.inertiaDeg (𝓞 F) = 1 ∧ q₂.1.inertiaDeg (𝓞 F) = 1) := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_prime : x.2.1.IsPrime := x.2.2.1
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := h𝔭_prime.isMaximal h𝔭_ne
    have hcard2 : Nat.card ((x.2.1).primesOver (𝓞 K)) = 2 :=
      (hP_hyp x.1.1 x.1.2 x.2.1 x.2.2).2.2
    rcases Nat.card_eq_two_iff.mp hcard2 with ⟨q₁, q₂, hq_ne, hq_univ⟩
    have hsum := Ideal.sum_ramification_inertia_eq_finrank x.2.1 (𝓞 K)
    rw [hfin_OF_OK] at hsum
    have huniv : (Finset.univ : Finset ((x.2.1).primesOver (𝓞 K))) = {q₁, q₂} := by
      ext q
      have hmem : q ∈ ({q₁, q₂} : Set ((x.2.1).primesOver (𝓞 K))) := by
        rw [hq_univ]; trivial
      simpa using hmem
    rw [huniv, Finset.sum_pair hq_ne] at hsum
    have : q₁.1.IsPrime := q₁.2.1
    have : q₂.1.IsPrime := q₂.2.1
    have hpos_e1 : 0 < q₁.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₁.1 (𝓞 F)
    have hpos_f1 : 0 < q₁.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₁.1 (𝓞 F)
    have hpos_e2 : 0 < q₂.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos q₂.1 (𝓞 F)
    have hpos_f2 : 0 < q₂.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q₂.1 (𝓞 F)
    have hmul1 : 1 ≤ q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e1 hpos_f1)
    have hmul2 : 1 ≤ q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) :=
      Nat.succ_le_of_lt (Nat.mul_pos hpos_e2 hpos_f2)
    have heq1 : q₁.1.ramificationIdx (𝓞 F) * q₁.1.inertiaDeg (𝓞 F) = 1 := by omega
    have heq2 : q₂.1.ramificationIdx (𝓞 F) * q₂.1.inertiaDeg (𝓞 F) = 1 := by omega
    have hf1 : q₁.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₁.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    have hf2 : q₂.1.inertiaDeg (𝓞 F) = 1 := by
      by_contra h
      have : 2 ≤ q₂.1.inertiaDeg (𝓞 F) := by omega
      nlinarith
    exact ⟨q₁, q₂, hq_ne, hf1, hf2⟩
  choose q₁ q₂ hq_ne hq_inert using h_pair
  have hrelNorm_q1 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₁ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq1_ne : (q₁ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₁ x).2
    have hq1_max : (q₁ x).1.IsMaximal := (q₁ x).2.1.isMaximal hq1_ne
    have hlo : (q₁ x).1.LiesOver x.2.1 := (q₁ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₁ x).1 x.2.1,
      (hq_inert x).1, pow_one]
  have hrelNorm_q2 : ∀ x : Idx, Ideal.relNorm (𝓞 F) (q₂ x).1 = x.2.1 := by
    intro x
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
    have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
    have hq2_ne : (q₂ x).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver h𝔭_ne (q₂ x).2
    have hq2_max : (q₂ x).1.IsMaximal := (q₂ x).2.1.isMaximal hq2_ne
    have hlo : (q₂ x).1.LiesOver x.2.1 := (q₂ x).2.2
    rw [Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 F) (q₂ x).1 x.2.1,
      (hq_inert x).2, pow_one]
  let G := ∀ x : Idx, Fin (k x.1.1 + 1)
  let Jfun : G → Ideal (𝓞 K) := fun g =>
    ∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))
  let L : Finset (Ideal (𝓞 K)) := Finset.univ.image Jfun
  have hL_ne : L.Nonempty := Finset.Nonempty.image Finset.univ_nonempty Jfun
  have hq1_ne_bot : ∀ x : Idx, (q₁ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₁ x).2
  have hq2_ne_bot : ∀ x : Idx, (q₂ x).1 ≠ ⊥ := fun x => by
    have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
    have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
    exact Ideal.ne_bot_of_mem_primesOver
      (Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2) (q₂ x).2
  have hJ_ne_bot : ∀ g : G, Jfun g ≠ ⊥ := fun g => by
    change (∏ x : Idx, (q₁ x).1 ^ (g x : ℕ) * (q₂ x).1 ^ (k x.1.1 - (g x : ℕ))) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro x _
    exact mul_ne_zero (pow_ne_zero _ (hq1_ne_bot x)) (pow_ne_zero _ (hq2_ne_bot x))
  have hL_ne_bot : ∀ J ∈ L, J ≠ ⊥ := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨g, _, rfl⟩
    exact hJ_ne_bot g
  have hrelNorm_J : ∀ g : G, Ideal.relNorm (𝓞 F) (Jfun g) = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    intro g
    simp only [Jfun, map_prod, map_mul, map_pow, hrelNorm_q1, hrelNorm_q2]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add]
    congr 1
    have hle : (g x : ℕ) ≤ k x.1.1 := Nat.le_of_lt_succ (g x).isLt
    omega
  have hL_rel : ∀ J₁ ∈ L, ∀ J₂ ∈ L, Ideal.relNorm (𝓞 F) J₁ = Ideal.relNorm (𝓞 F) J₂ := by
    intro J₁ hJ₁ J₂ hJ₂
    rcases Finset.mem_image.mp hJ₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨g₂, _, rfl⟩
    rw [hrelNorm_J g₁, hrelNorm_J g₂]
  have hidx_eq : ∀ {x y : Idx}, x.2.1 = y.2.1 → x = y := by
    intro x y hxy
    rcases x with ⟨⟨p, hp⟩, ⟨𝔭, h𝔭⟩⟩
    rcases y with ⟨⟨q, hq⟩, ⟨𝔮, h𝔮⟩⟩
    dsimp at hxy
    have hcomap : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
      have h1 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔭 = Ideal.span {(p : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔭.2 |>.symm
      have h2 : Ideal.comap (algebraMap ℤ (𝓞 F)) 𝔮 = Ideal.span {(q : ℤ)} :=
        (Ideal.liesOver_iff _ _).mp h𝔮.2 |>.symm
      rw [← h1, ← h2, hxy]
    have hpq : p = q := by
      have hnorm := congr_arg Ideal.absNorm hcomap
      simpa [Ideal.absNorm_span_natCast] using hnorm
    subst hpq
    have h𝔭𝔮 : (⟨𝔭, h𝔭⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) = ⟨𝔮, h𝔮⟩ :=
      Subtype.ext hxy
    rw [h𝔭𝔮]
  have hq1_q1 : ∀ {x y : Idx}, (q₁ x).1 = (q₁ y).1 → x = y := by
    intro x y h
    apply hidx_eq
    have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
    have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ y).1 :=
      (Ideal.liesOver_iff _ _).mp (q₁ y).2.2
    rw [h1, h2, h]
  have hq1_q2 : ∀ x y : Idx, (q₁ x).1 ≠ (q₂ y).1 := by
    intro x y h
    have hxy : x = y := by
      apply hidx_eq
      have h1 : x.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₁ x).1 :=
        (Ideal.liesOver_iff _ _).mp (q₁ x).2.2
      have h2 : y.2.1 = Ideal.comap (algebraMap (𝓞 F) (𝓞 K)) (q₂ y).1 :=
        (Ideal.liesOver_iff _ _).mp (q₂ y).2.2
      rw [h1, h2, h]
    subst hxy
    exact hq_ne x (Subtype.ext h)
  have hJ_inj : Function.Injective Jfun := by
    intro g₁ g₂ heq
    ext x
    have hcount : ∀ g : G,
        (UniqueFactorizationMonoid.normalizedFactors (Jfun g)).count (q₁ x).1 = (g x : ℕ) := by
      intro g
      have hnorm_prod : ∀ s : Finset Idx, ∀ u : Idx → Ideal (𝓞 K),
          (∀ y ∈ s, u y ≠ ⊥) →
          UniqueFactorizationMonoid.normalizedFactors (∏ y ∈ s, u y) =
            ∑ y ∈ s, UniqueFactorizationMonoid.normalizedFactors (u y) := by
        intro s u hu
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact UniqueFactorizationMonoid.normalizedFactors_one
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has]
          have ha : u a ≠ 0 := hu a (Finset.mem_insert_self a s)
          have hs : ∏ y ∈ s, u y ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro y hy
            exact hu y (Finset.mem_insert_of_mem hy)
          rw [UniqueFactorizationMonoid.normalizedFactors_mul ha hs, ih]
          intro y hy
          exact hu y (Finset.mem_insert_of_mem hy)
      have hfac := hnorm_prod Finset.univ
        (fun y => (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))
        (fun y _ => mul_ne_zero (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)))
      have hcount_sum : ∀ (s : Finset Idx) (m : Idx → Multiset (Ideal (𝓞 K))),
          Multiset.count (q₁ x).1 (∑ y ∈ s, m y) = ∑ y ∈ s, Multiset.count (q₁ x).1 (m y) := by
        intro s m
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, Multiset.count_add, ih]
      change (UniqueFactorizationMonoid.normalizedFactors
        (∏ y : Idx, (q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 = _
      rw [hfac, hcount_sum]
      have hterm : ∀ y : Idx,
          (UniqueFactorizationMonoid.normalizedFactors
            ((q₁ y).1 ^ (g y : ℕ) * (q₂ y).1 ^ (k y.1.1 - (g y : ℕ)))).count (q₁ x).1 =
            if y = x then (g x : ℕ) else 0 := by
        intro y
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
            (pow_ne_zero _ (hq1_ne_bot y)) (pow_ne_zero _ (hq2_ne_bot y)),
          Multiset.count_add,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_pow]
        have hp1 : Prime (q₁ y).1 := Ideal.prime_of_isPrime (hq1_ne_bot y) (q₁ y).2.1
        have hp2 : Prime (q₂ y).1 := Ideal.prime_of_isPrime (hq2_ne_bot y) (q₂ y).2.1
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp1.irreducible,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hp2.irreducible,
          normalize_eq, normalize_eq]
        simp only [Multiset.count_nsmul, Multiset.count_singleton]
        have hne2 : (q₁ x).1 ≠ (q₂ y).1 := hq1_q2 x y
        rw [if_neg hne2, mul_zero, add_zero]
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hne1 : (q₁ x).1 ≠ (q₁ y).1 := fun h => hyx (hq1_q1 h).symm
          rw [if_neg hne1, if_neg hyx]
          simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg hy)
        (fun hx => absurd (Finset.mem_univ x) hx), if_pos rfl]
    have hc1 := hcount g₁
    have hc2 := hcount g₂
    rw [heq] at hc1
    omega
  obtain ⟨J₀, hJ₀_mem, B, hB_prop, hL_card⟩ := hH3 L hL_ne hL_ne_bot hL_rel
  have hJ₀_bot : J₀ ≠ ⊥ := hL_ne_bot J₀ hJ₀_mem
  have hrelNorm_J₀ : Ideal.relNorm (𝓞 F) J₀ = ∏ x : Idx, x.2.1 ^ (k x.1.1) := by
    rcases Finset.mem_image.mp hJ₀_mem with ⟨g₀, _, rfl⟩
    exact hrelNorm_J g₀
  have habsNorm_J₀ : Ideal.absNorm J₀ =
      ∏ p : {p // p ∈ S_Q},
        p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) := by
    rw [← Ideal.absNorm_relNorm (R := 𝓞 F) (I := J₀), hrelNorm_J₀, map_prod]
    simp only [map_pow]
    have hx_norm : ∀ x : Idx, Ideal.absNorm x.2.1 = x.1.1 ^ (x.2.1.inertiaDeg ℤ) := by
      intro x
      have hp_prime : x.1.1.Prime := (hSQ x.1.1 x.1.2).1
      have hIp_ne : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Int.natCast_ne_zero.mpr hp_prime.ne_zero
      have hIp_max : (Ideal.span {(x.1.1 : ℤ)} : Ideal ℤ).IsMaximal :=
        ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hp_prime)).isMaximal hIp_ne
      have h𝔭_ne : x.2.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hIp_ne x.2.2
      have h𝔭_max : x.2.1.IsMaximal := x.2.2.1.isMaximal h𝔭_ne
      have hlo : x.2.1.LiesOver (Ideal.span {(x.1.1 : ℤ)}) := x.2.2.2
      rw [← Ideal.absNorm_relNorm (R := ℤ) (I := x.2.1),
        Ideal.relNorm_eq_pow_of_isMaximal (R := ℤ) x.2.1 (Ideal.span {(x.1.1 : ℤ)}),
        map_pow, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
    simp_rw [hx_norm, ← pow_mul]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, mul_comm]
  have hfsum_eq : ∀ p : {p // p ∈ S_Q},
      e p.1 * (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), 𝔭.1.inertiaDeg ℤ) = d := by
    intro p
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔭 _ => ?_
    rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
  have habs_pos : 0 < Ideal.absNorm J₀ := by
    rw [habsNorm_J₀]
    refine Finset.prod_pos fun p _ => pow_pos (hSQ p.1 p.2).1.pos _
  have hL_card_eq : L.card = ∏ p : {p // p ∈ S_Q},
      (k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) := by
    rw [Finset.card_image_of_injective Finset.univ hJ_inj, Finset.card_univ,
      Fintype.card_pi, Fintype.prod_sigma]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hprod_lb :
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤ (L.card : ℝ) := by
    rw [hL_card_eq, Nat.cast_prod, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    have hf_pos : (0 : ℝ) < f p.1 := by exact_mod_cast (hSQ p.1 p.2).2.2.1
    have hk_ge : (1 : ℝ) ≤ (k p.1 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k p.1 := Nat.cast_nonneg _
      linarith
    have hp_prime : p.1.Prime := (hSQ p.1 p.2).1
    have hIp_prime : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p.1 : ℤ)}) (𝓞 F)
    rw [hfin_Z_OF] at hsum
    have hd_le_nat :
        d ≤ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
      calc d = ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
              𝔭.1.ramificationIdx ℤ * 𝔭.1.inertiaDeg ℤ := hsum.symm
        _ ≤ ∑ _ : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F), e p.1 * f p.1 := by
          refine Finset.sum_le_sum fun 𝔭 _ => ?_
          rw [(hP_hyp p.1 p.2 𝔭.1 𝔭.2).1]
          exact Nat.mul_le_mul_left _ (hP_hyp p.1 p.2 𝔭.1 𝔭.2).2.1
        _ = Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) * (e p.1 * f p.1) := by
          simp [Finset.sum_const, smul_eq_mul]
    have hd_le_real : (d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)) ≤
        (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) := by
      rw [div_le_iff₀ (mul_pos he_pos hf_pos)]
      exact_mod_cast hd_le_nat
    calc ((k p.1 : ℝ) + 1) ^ ((d : ℝ) / ((e p.1 : ℝ) * (f p.1 : ℝ)))
        ≤ ((k p.1 : ℝ) + 1) ^
            (Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_ge hd_le_real
      _ = ((k p.1 + 1) ^ Fintype.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)) : ℕ) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
  have hd_real_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hcardW : Fintype.card (InfinitePlace K) = d := by
    have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add] at h1
    have h2 : Module.finrank ℚ K = 2 * InfinitePlace.nrComplexPlaces K :=
      IsTotallyComplex.finrank K
    have h3 : Module.finrank ℚ K = d * 2 := by
      rw [← Algebra.IsQuadraticExtension.finrank_eq_two F K]
      exact (Module.finrank_mul_finrank ℚ F K).symm
    omega
  let eW : InfinitePlace K ≃ Fin d := Fintype.equivFinOfCardEq hcardW
  let φ : Fin d → (K →+* ℂ) := fun i => (eW.symm i).embedding
  have hprod_inf : ∀ x : K, ∏ i : Fin d, ‖φ i x‖ ^ 2 = |(Algebra.norm ℚ x : ℝ)| := by
    intro x
    have hterm : ∀ i : Fin d, ‖φ i x‖ ^ 2 = (eW.symm i) x ^ (eW.symm i).mult := by
      intro i
      rw [InfinitePlace.norm_embedding_eq, IsTotallyComplex.mult_eq]
    simp_rw [hterm]
    rw [Equiv.prod_comp eW.symm (fun w : InfinitePlace K => w x ^ w.mult)]
    have hinf := InfinitePlace.prod_eq_abs_norm x
    simpa [Rat.cast_abs] using hinf
  let embedFun : K → (Fin (2 * d) → ℝ) := fun x q =>
    let p := idxEquiv d |>.symm q
    if p.2 = 0 then (φ p.1 x).re / √(d : ℝ) else (φ p.1 x).im / √(d : ℝ)
  let embed : K →+ EuclideanSpace ℝ (Fin (2 * d)) :=
    { toFun := fun x => (EuclideanSpace.equiv (Fin (2 * d)) ℝ).symm (embedFun x)
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp [embedFun]
      map_add' := fun x y => by
        apply (EuclideanSpace.equiv (Fin (2 * d)) ℝ).injective
        ext q
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, embedFun]
        split_ifs <;> simp [add_div] }
  have hsqrt_ne : √(d : ℝ) ≠ 0 := by positivity
  have hnorm_sq : ∀ x : K, ‖embed x‖ ^ 2 = (d : ℝ)⁻¹ * ∑ i : Fin d, ‖φ i x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcomp : ∀ q : Fin (2 * d), (embed x) q = embedFun x q := fun q => rfl
    simp_rw [hcomp]
    rw [← Equiv.sum_comp (idxEquiv d)]
    have hsplit : ∀ i : Fin d,
        (∑ j : Fin 2, (embedFun x (idxEquiv d (i, j))) ^ 2) = ‖φ i x‖ ^ 2 / (d : ℝ) := by
      intro i
      rw [Fin.sum_univ_two]
      have h0 : embedFun x (idxEquiv d (i, 0)) = (φ i x).re / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      have h1 : embedFun x (idxEquiv d (i, 1)) = (φ i x).im / √(d : ℝ) := by
        simp [embedFun, Equiv.symm_apply_apply]
      rw [h0, h1, div_pow, div_pow, ← add_div, Real.sq_sqrt hd_real_pos.le]
      have hz : ‖φ i x‖ ^ 2 = (φ i x).re ^ 2 + (φ i x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hz]
    simp_rw [Fintype.sum_prod_type, hsplit, ← Finset.sum_div, div_eq_inv_mul]
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hembed_inj : Function.Injective embed := by
    intro x y hxy
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv d (i₀, 0))) hxy
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 * d)) => v (idxEquiv d (i₀, 1))) hxy
    have h0' : (φ i₀ x).re / √(d : ℝ) = (φ i₀ y).re / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h0
    have h1' : (φ i₀ x).im / √(d : ℝ) = (φ i₀ y).im / √(d : ℝ) := by
      simpa [embed, embedFun, Equiv.symm_apply_apply] using h1
    have hre : (φ i₀ x).re = (φ i₀ y).re := by
      have h := congr_arg (· * √(d : ℝ)) h0'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    have him : (φ i₀ x).im = (φ i₀ y).im := by
      have h := congr_arg (· * √(d : ℝ)) h1'
      simpa [div_mul_cancel₀ _ hsqrt_ne] using h
    exact (φ i₀).injective (Complex.ext hre him)
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))) :=
    { carrier := {v | ∃ x : K,
        (∀ a ∈ J₀, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = x * algebraMap (𝓞 K) K a) ∧
        embed x = v}
      zero_mem' := ⟨0, fun a _ => ⟨0, by simp⟩, by simp⟩
      add_mem' := by
        rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨x + y, fun a ha => ?_, map_add embed x y⟩
        rcases hx a ha with ⟨bx, hbx⟩
        rcases hy a ha with ⟨byy, hby⟩
        refine ⟨bx + byy, ?_⟩
        rw [map_add, hbx, hby, add_mul]
      smul_mem' := by
        rintro c v ⟨x, hx, rfl⟩
        refine ⟨(c : ℤ) • x, fun a ha => ?_, map_zsmul embed c x⟩
        rcases hx a ha with ⟨bx, hbx⟩
        refine ⟨c • bx, ?_⟩
        rw [zsmul_eq_mul, map_mul, map_intCast, hbx, zsmul_eq_mul, mul_assoc] }
  let πFun : EuclideanSpace ℝ (Fin (2 * d)) →+ ℝ² :=
    { toFun := fun v => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![√(d : ℝ) * v (idxEquiv d (i₀, 0)), √(d : ℝ) * v (idxEquiv d (i₀, 1))]
      map_zero' := by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp
      map_add' := fun u v => by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext j
        fin_cases j <;> simp [mul_add] }
  let π : Λ →+ ℝ² := πFun.comp Λ.subtype.toAddMonoidHom
  have hπ_embed : ∀ (x : K) (hx : embed x ∈ Λ),
      π ⟨embed x, hx⟩ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im] := by
    intro x hx
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext j
    fin_cases j
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
    · simp [π, πFun, embed, embedFun, Equiv.symm_apply_apply, mul_div_cancel₀ _ hsqrt_ne]
  have hπ_norm : ∀ (x : K) (hx : embed x ∈ Λ), ‖π ⟨embed x, hx⟩‖ = ‖φ i₀ x‖ := by
    intro x hx
    rw [hπ_embed x hx]
    have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]‖ ^ 2 =
        ‖φ i₀ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 0 =
          (φ i₀ x).re := rfl
      have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]) 1 =
          (φ i₀ x).im := rfl
      rw [h0, h1, Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![(φ i₀ x).re, (φ i₀ x).im]),
      norm_nonneg (φ i₀ x)]
  have hπ_inj : Function.Injective π := by
    intro u v huv
    rcases u with ⟨u, x, hx, rfl⟩
    rcases v with ⟨v, y, hy, rfl⟩
    rw [hπ_embed x ⟨x, hx, rfl⟩, hπ_embed y ⟨y, hy, rfl⟩] at huv
    have hc := congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) huv
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hre : (φ i₀ x).re = (φ i₀ y).re := congr_fun hc 0
    have him : (φ i₀ x).im = (φ i₀ y).im := congr_fun hc 1
    have hxy : x = y := (φ i₀).injective (Complex.ext hre him)
    exact Subtype.ext (congr_arg embed hxy)
  let ρ : ℝ := (Ideal.absNorm J₀ : ℝ) ^ (-(1 : ℝ) / (2 * (d : ℝ)))
  have habs_real_pos : (0 : ℝ) < Ideal.absNorm J₀ := by exact_mod_cast habs_pos
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos habs_real_pos _
  have hρ_lb : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := by
    intro v hv_ne
    rcases v with ⟨v, x, hxJ, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply hv_ne
      exact Subtype.ext (by simp [h0])
    have hlow : (Ideal.absNorm J₀ : ℝ)⁻¹ ≤ |(Algebra.norm ℚ x : ℝ)| :=
      inv_ideal_norm_lower K J₀ hJ₀_bot habs_pos hx0 hxJ
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d => (d : ℝ)⁻¹) (fun i : Fin d => ‖φ i x‖ ^ 2)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hd_real_pos.ne'])
      (fun _ _ => by positivity)
    have hlhs : ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ =
        |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ := by
      rw [Real.finsetProd_rpow Finset.univ (fun i : Fin d => ‖φ i x‖ ^ 2)
        (fun _ _ => by positivity), hprod_inf x]
    have hrhs : ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 = ‖embed x‖ ^ 2 := by
      rw [← Finset.mul_sum, hnorm_sq x]
    have hrpow : ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ ≤ ‖embed x‖ ^ 2 := by
      calc ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹
          ≤ |(Algebra.norm ℚ x : ℝ)| ^ (d : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) hlow (by positivity)
        _ = ∏ i : Fin d, (‖φ i x‖ ^ 2) ^ (d : ℝ)⁻¹ := hlhs.symm
        _ ≤ ∑ i : Fin d, (d : ℝ)⁻¹ * ‖φ i x‖ ^ 2 := hamgm
        _ = ‖embed x‖ ^ 2 := hrhs
    have hρsq : ρ ^ 2 = ((Ideal.absNorm J₀ : ℝ)⁻¹) ^ (d : ℝ)⁻¹ := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul habs_real_pos.le, Real.inv_rpow habs_real_pos.le,
        ← Real.rpow_neg habs_real_pos.le]
      congr 1
      push_cast
      field_simp [hd_real_pos.ne']
    rw [← hρsq] at hrpow
    by_contra! hlt
    nlinarith [norm_nonneg (embed x), hρ_pos]
  have hρ_inv : ρ⁻¹ = ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) := by
    dsimp [ρ]
    rw [neg_div, Real.rpow_neg habs_real_pos.le, inv_inv]
    rw [habsNorm_J₀, Nat.cast_prod]
    have hprod_rpow :
        (∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ)) ^ (1 / (2 * (d : ℝ))) =
        ∏ p : {p // p ∈ S_Q},
          ((p.1 ^ (k p.1 * ∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
            𝔭.1.inertiaDeg ℤ) : ℕ) : ℝ) ^ (1 / (2 * (d : ℝ))) :=
      (Real.finsetProd_rpow Finset.univ _ (fun _ _ => Nat.cast_nonneg _) _).symm
    rw [hprod_rpow, ← Finset.prod_coe_sort S_Q]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < p.1 := by exact_mod_cast (hSQ p.1 p.2).1.pos
    have he_pos : (0 : ℝ) < e p.1 := by exact_mod_cast (hSQ p.1 p.2).2.1
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    push_cast
    have hfsum := congr_arg ((↑) : ℕ → ℝ) (hfsum_eq p)
    push_cast at hfsum
    rw [← hfsum]
    have hfsum_ne : (∑ 𝔭 : (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F),
        (𝔭.1.inertiaDeg ℤ : ℝ)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfsum
      exact hd_real_pos.ne' hfsum.symm
    field_simp [he_pos.ne', hfsum_ne]
  let toΛ : {β // β ∈ B} → Λ := fun β =>
    ⟨embed β.1, β.1, (hB_prop β.1 β.2).1, rfl⟩
  let S : Finset Λ := B.attach.image toΛ
  have hS_card : S.card = B.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (hembed_inj (congr_arg Subtype.val hab))
  have hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    have hnorm_all : ∀ i : Fin d, ‖φ i β‖ = 1 :=
      fun i => cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i)
    have hsq : ‖embed β‖ ^ 2 = 1 := by
      rw [hnorm_sq β]
      simp [hnorm_all, Finset.sum_const, inv_mul_cancel₀ hd_real_pos.ne']
    by_contra! hlt
    nlinarith [norm_nonneg (embed β)]
  have hS_π : ∀ v ∈ S, ‖π v‖ = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβB⟩, _, rfl⟩
    rw [hπ_norm β ⟨β, (hB_prop β hβB).1, rfl⟩]
    exact cm_norm_one_embedding_norm F K (hB_prop β hβB).2 (φ i₀)
  refine ⟨Λ, ρ, π, S, hρ_pos, hρ_lb, hπ_inj, hS_norm, hS_π, hρ_inv.le, ?_⟩
  rw [hS_card]
  exact hprod_lb.trans hL_card

end H4Proof
end Ideals
section AbsoluteClass

/-!
The ramification and inertia degree formula bounds the number of prime ideals above
each rational prime by the degree of the field. Give those prime ideals distinct
positions. Factoring a nonzero ideal and recording its rational primes at the assigned
positions gives a tuple of positive integers. The tuple recovers the ideal, and its
entries multiply to at most the ideal norm. Summing gives the zeta bound.
-/

open scoped BigOperators
open Ideal NumberField Module UniqueFactorizationMonoid Finset

noncomputable section
namespace SawinTuple

abbrev Atom (F : Type*) [Field F] [NumberField F] :=
  {P : Ideal (𝓞 F) // Prime P}

variable {F : Type*} [Field F] [NumberField F]

def below (P : Atom F) : Nat.Primes := by
  letI : P.1.IsPrime := Ideal.isPrime_of_prime P.2
  letI : NeZero P.1 := ⟨P.2.ne_zero⟩
  exact ⟨(P.1.under ℤ).absNorm, Nat.absNorm_under_prime P.1⟩

def abovePrime (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) :=
  (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)

lemma mem_over (P : Atom F) : P.1 ∈ abovePrime F (below P) :=
  ⟨Ideal.isPrime_of_prime P.2, Int.liesOver_span_absNorm P.1⟩

/-- Each prime above p contributes at least one to the degree formula. -/
def indexOver (p : Nat.Primes) : ↥(abovePrime F p) ↪ Fin (finrank ℚ F) := by
  classical
  let : Fact p.1.Prime := ⟨p.2⟩
  let q : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
  let : q.IsMaximal := inferInstanceAs (Ideal.span {(p.1 : ℤ)}).IsMaximal
  have h : Fintype.card (q.primesOver (𝓞 F)) ≤ finrank ℚ F := calc
    _ = ∑ _ : q.primesOver (𝓞 F), 1 := by simp
    _ ≤ ∑ u : q.primesOver (𝓞 F), u.1.ramificationIdx ℤ * u.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro u _
      let : u.1.IsPrime := u.2.1
      exact Nat.mul_pos (by apply Ideal.ramificationIdx_pos) (by apply Ideal.inertiaDeg_pos)
    _ = _ := (Ideal.sum_ramification_inertia_eq_finrank q (𝓞 F)).trans (RingOfIntegers.rank F)
  exact (Fintype.equivFin (q.primesOver (𝓞 F))).toEmbedding.trans (Fin.castLEEmb h)

def label (P : Atom F) : Fin (finrank ℚ F) × Nat.Primes :=
  (indexOver (below P) ⟨P.1, mem_over P⟩, below P)

lemma same_index {p q : Nat.Primes} {A B : Ideal (𝓞 F)}
    (ha : A ∈ abovePrime F p) (hb : B ∈ abovePrime F q) (ep : p = q)
    (ei : indexOver p ⟨A,ha⟩ = indexOver q ⟨B,hb⟩) : A = B := by
  subst q
  exact congrArg Subtype.val ((indexOver p).injective ei)

lemma label_injective : Function.Injective (label (F := F)) := by
  intro A B h
  exact Subtype.ext (same_index (mem_over A) (mem_over B) (congrArg Prod.snd h)
    (congrArg Prod.fst h))

lemma below_le_norm (P : Atom F) : (below P : ℕ) ≤ P.1.absNorm := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.2.ne_zero)
  · exact Int.absNorm_under_dvd_absNorm P.1

def atoms (I : Ideal (𝓞 F)) : Multiset (Atom F) :=
  (normalizedFactors I).attach.map fun p => ⟨p.1, prime_of_normalized_factor _ p.2⟩

lemma atoms_map (I : Ideal (𝓞 F)) :
    (atoms I).map Subtype.val = normalizedFactors I := by
  simp [atoms, Multiset.map_map]

lemma atoms_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ((atoms I).map Subtype.val).prod = I := by
  rw [atoms_map, Ideal.prod_normalizedFactors_eq_self hI]

def entries {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : Multiset ℕ :=
  (m.filter (fun a => a.1 = i)).map fun a => a.2.1

def column {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : ℕ :=
  (entries m i).prod

lemma entries_count {d : ℕ} (m : Multiset (Fin d × Nat.Primes))
    (i : Fin d) (p : Nat.Primes) : (entries m i).count p.1 = m.count (i,p) := by
  induction m using Multiset.induction_on with
  | empty => simp [entries]
  | cons a m ih =>
    obtain ⟨j,q⟩ := a
    by_cases hi : j = i
    · subst j
      by_cases hp : q = p
      · subst q
        simpa [entries, Multiset.count_cons] using ih
      · have hn : q.1 ≠ p.1 := fun h => hp (Subtype.ext h)
        simpa [entries, Multiset.count_cons, hp, Ne.symm hp, hn, Ne.symm hn] using ih
    · simpa [entries, Multiset.count_cons, hi, Ne.symm hi] using ih

/-- Factoring a coordinate recovers the primes recorded in that position. -/
lemma decode {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    normalizedFactors (column m i) = entries m i := by
  apply normalizedFactors_prod_of_prime
  intro n hn
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hn
  exact a.2.2.prime

lemma column_injective {d : ℕ} : Function.Injective (@column d) := by
  intro u v h
  apply Multiset.ext.mpr
  rintro ⟨i,p⟩
  rw [← entries_count u i p, ← entries_count v i p, ← decode, ← decode, congrFun h i]

lemma column_cons {d : ℕ} (a : Fin d × Nat.Primes)
    (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    column (a ::ₘ m) i = (if a.1 = i then a.2.1 else 1) * column m i := by
  by_cases h : a.1 = i <;> simp [column, entries, h]

lemma column_prod {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) :
    (∏ i, column m i) = (m.map fun a => a.2.1).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [column, entries]
  | cons a m ih =>
    simp only [column_cons, Finset.prod_mul_distrib, ih, Multiset.map_cons, Multiset.prod_cons]
    simp

def tuple (I : Ideal (𝓞 F)) : Fin (finrank ℚ F) → ℕ :=
  column ((atoms I).map label)

lemma tuple_inj : Set.InjOn (tuple (F := F)) {I | I ≠ ⊥} := by
  intro I hi J hj h
  have h1 := column_injective h
  have h2 := Multiset.map_injective label_injective h1
  exact (atoms_prod I hi).symm.trans ((congrArg (fun m : Multiset (Atom F) =>
    (m.map Subtype.val).prod) h2).trans (atoms_prod J hj))

lemma tuple_prod_le (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ i, tuple I i) ≤ I.absNorm := by
  rw [tuple, column_prod, Multiset.map_map]
  have bound (m : Multiset (Atom F)) :
      (m.map fun P => (below P : ℕ)).prod ≤ (m.map fun P => P.1.absNorm).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using
        Nat.mul_le_mul (below_le_norm P) ih
  apply (bound (atoms I)).trans_eq
  calc
    _ = Ideal.absNorm (((atoms I).map Subtype.val).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    _ = I.absNorm := congrArg (fun J : Ideal (𝓞 F) => J.absNorm) (atoms_prod I hI)

lemma tuple_pos (I : Ideal (𝓞 F)) (i : Fin (finrank ℚ F)) :
    0 < tuple I i := by
  change 0 < (entries _ _).prod
  apply Nat.pos_of_ne_zero
  rw [Ne, Multiset.prod_eq_zero_iff]
  rintro h
  obtain ⟨a, _, e⟩ := Multiset.mem_map.mp h
  exact a.2.2.ne_zero e

lemma tuple_sum (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (d : ℕ) : HasSum (fun a : Fin d → ℕ => ∏ i, w (a i)) ((∑' n, w n) ^ d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let v (a : Fin d → ℕ) := ∏ i, w (a i)
    have hv : ∀ a, 0 ≤ v a := fun a => Finset.prod_nonneg fun i _ => hw (a i)
    have vv : Summable v := ih.summable
    have hm : Summable (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2) :=
      Summable.mul_of_nonneg (f := w) (g := v) hs vv hw hv
    have mixed : HasSum (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2)
        ((∑' n, w n) * (∑' n, w n) ^ d) := hs.hasSum.mul ih hm
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff.mp
    apply mixed.congr_fun
    rintro ⟨x,a⟩
    change (∏ i : Fin (d+1), w (Fin.consEquiv (fun _ : Fin (d+1) => ℕ) (x,a) i)) = w x * ∏ i, w (a i)
    rw [Fin.prod_univ_succ] <;> rfl

end SawinTuple
end

/-! An absolute class number bound with exponential dependence on degree.
Minkowski gives one small representative per class. The tuple injection of
PR 166358 then bounds their weighted sum, with no residue estimate. -/

namespace SawinClass
open NumberField Module Finset Real SawinTuple Filter
open scoped NumberField nonZeroDivisors

theorem series_bound :
    (∑' n : ℕ, (n:ℝ)^(-(17/16:ℝ))) ≤ 17 := by
  let f (x : ℝ) := x ^ (-(17/16:ℝ))
  have hs : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr (by norm_num)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb : 1 ≤ b := by omega
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have anti : AntitoneOn f (Set.Icc ((1:ℕ):ℝ) b) := by
    intro x hx y _ h
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) h (by norm_num)
  have comp := anti.sum_le_integral_Ico hb
  rw [Nat.cast_one] at comp
  have away : (0:ℝ) ∉ Set.uIcc 1 (b:ℝ) := by
    rw [Set.uIcc_of_le hb']
    simp
  unfold f at comp
  rw [integral_rpow (Or.inr ⟨by norm_num,away⟩), Real.one_rpow] at comp
  rw [sum_Ico_eq_sub _ hb, sum_range_one] at comp
  rw [sum_range_succ']
  simp only [f, Nat.cast_zero, Real.zero_rpow (by norm_num : -(17/16:ℝ) ≠ 0), add_zero,
    zero_add, Nat.cast_one, Real.one_rpow] at comp ⊢
  rw [show -(17/16:ℝ)+1 = -(1/16) by norm_num, div_eq_mul_inv _ (-(1/16:ℝ)),
    show (-(1/16:ℝ))⁻¹ = -16 by norm_num] at comp
  linarith only [comp, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) b) (-(1/16:ℝ))]

theorem small_representatives (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (d : ℕ) (rank : finrank ℚ K = 2*d)
    (disc : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^d) :
    ∃ a : ClassGroup (𝓞 K) → Ideal (𝓞 K), Function.Injective a ∧
      ∀ c, a c ≠ ⊥ ∧ ((a c).absNorm : ℝ) ≤ ((2:ℝ)^128)^d := by
  choose I eq norm using (exists_ideal_in_class_of_norm_le (K := K))
  refine ⟨fun c => (I c).val, fun i j h => ?_, fun c => ⟨mem_nonZeroDivisors_iff_ne_zero.mp
    (I c).property, (norm c).trans ?_⟩⟩
  · exact (eq i).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext h : I i = I j)).trans (eq j))
  · have places : InfinitePlace.nrComplexPlaces K = d := by
      have := IsTotallyComplex.finrank K
      omega
    have fac : ((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ) ^ finrank ℚ K ≤ 1 := by
      have hp : 0 < finrank ℚ K := Module.finrank_pos
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.factorial_le_pow _
    have pi : (4:ℝ) / π ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [places, show (2:ℝ)^128 = 2 * 2^127 by ring, mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) pi _) ?_ (by positivity) (by positivity)
    exact (mul_le_of_le_one_left (by positivity) fac).trans disc

theorem class_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (d : ℕ) (rank : finrank ℚ K = 2*d)
    (disc : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^d) :
    (classNumber K : ℝ) ≤ ((2:ℝ)^145)^d := by
  classical
  obtain ⟨a,inj,ha⟩ := small_representatives K d rank disc
  let w (n : ℕ) := (n:ℝ)^(-(17/16:ℝ))
  have wn : ∀ n, 0 ≤ w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ws : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  let W (x : Fin (finrank ℚ K) → ℕ) := ∏ i, w (x i)
  have hw : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => wn _
  have sum := tuple_sum w wn ws (finrank ℚ K)
  let e (c : ClassGroup (𝓞 K)) := tuple (a c)
  have he : Function.Injective e := fun i j h => inj (tuple_inj (ha i).1 (ha j).1 h)
  have each (c : ClassGroup (𝓞 K)) : (((2:ℝ)^136)^d)⁻¹ ≤ W (e c) := by
    have pos : 0 < ∏ i, tuple (a c) i := Finset.prod_pos fun i _ => tuple_pos _ _
    have le : ((∏ i, tuple (a c) i : ℕ) : ℝ) ≤ ((2:ℝ)^128)^d :=
      (Nat.cast_le.mpr (tuple_prod_le _ (ha c).1)).trans (ha c).2
    change _ ≤ ∏ i, (tuple (a c) i : ℝ)^(-(17/16:ℝ))
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod]
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast pos) le (by norm_num))
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), ← pow_mul, ← Real.rpow_natCast]
    exact le_of_eq (by push_cast; ring_nf)
  have total : (classNumber K : ℝ) * (((2:ℝ)^136)^d)⁻¹ ≤ (17:ℝ)^(2*d) := by
    calc
      _ = ∑ _ : ClassGroup (𝓞 K), (((2:ℝ)^136)^d)⁻¹ := by simp [classNumber]
      _ ≤ ∑ c, W (e c) := Finset.sum_le_sum fun i _ => each i
      _ = ∑ x ∈ univ.image e, W x := (Finset.sum_image he.injOn).symm
      _ ≤ ∑' x, W x := sum.summable.sum_le_tsum _ (fun i _ => hw i)
      _ = (∑' n, w n) ^ finrank ℚ K := sum.tsum_eq
      _ ≤ _ := by rw [rank]; exact pow_le_pow_left₀ (tsum_nonneg wn) series_bound _
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_mul, ← mul_pow] at total
  exact total.trans (pow_le_pow_left₀ (by positivity) (by norm_num) _)

end SawinClass
end AbsoluteClass
section ComplexExtension
open NumberField

namespace OMA.SawinLocal

/-- In relative degree two, two distinct primes above a base prime exhaust its fiber. -/
theorem two_primes_over_card {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2)
    (P : Ideal (𝓞 F)) [P.IsPrime] (Q R : P.primesOver (𝓞 K)) (hQR : Q ≠ R) :
    Nat.card (P.primesOver (𝓞 K)) = 2 := by
  classical
  let : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have total := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, hdeg] at total
  have upper : Fintype.card (P.primesOver (𝓞 K)) ≤ 2 := calc
    _ = ∑ _ : P.primesOver (𝓞 K), 1 := by simp
    _ ≤ ∑ q : P.primesOver (𝓞 K), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
      Finset.sum_le_sum fun q _ => Nat.mul_pos (Ideal.ramificationIdx_pos q.1 (𝓞 F))
        (Ideal.inertiaDeg_pos q.1 (𝓞 F))
    _ = 2 := total
  have lower : 1 < Fintype.card (P.primesOver (𝓞 K)) := Fintype.one_lt_card_iff.mpr ⟨Q, R, hQR⟩
  rw [Nat.card_eq_fintype_card]
  omega

end OMA.SawinLocal

/- A separable residue root separates two primes by the quadratic involution.
This argument does not require the integral order to be monogenic. -/
namespace SawinSplitting

theorem distinct_primes_of_quadratic_root
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [Nonempty (p.primesOver B)] (σ : B ≃ₐ[A] B)
    (s t a : A) (w : B)
    (hw : w^2 - algebraMap A B s*w + algebraMap A B t = 0)
    (hs : σ w = algebraMap A B s-w)
    (ha : a^2-s*a+t ∈ p) (hsep : 2*a-s ∉ p) :
    ∃ P Q : p.primesOver B, P ≠ Q := by
  classical
  let P := Classical.choice (inferInstance : Nonempty (p.primesOver B))
  let Q : p.primesOver B := ⟨P.val.comap σ.toAlgHom, Ideal.IsPrime.comap _,
    Ideal.comap_liesOver (p := p) (Q := P.val) σ.toAlgHom⟩
  refine ⟨P,Q,fun eqn => ?_⟩
  have fixed (x : B) (hx : x ∈ P.val) : σ x ∈ P.val := by
    change x ∈ Q.val
    rwa [← eqn]
  let S := algebraMap A B s
  let D := algebraMap A B a
  have prod : (w-D)*(w-(S-D)) ∈ P.val := by
    have h := (Ideal.mem_of_liesOver P.val p _).mp ha
    apply (P.val.neg_mem_iff).mp
    convert h using 1
    dsimp [S,D]
    simp only [map_add,map_sub,map_mul,map_pow]
    linear_combination -hw
  have both : w-D ∈ P.val ∧ w-(S-D) ∈ P.val := by
    rcases P.property.1.mem_or_mem prod with h | h
    · refine ⟨h,?_⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,hs,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
    · refine ⟨?_,h⟩
      have hh := P.val.neg_mem (fixed _ h)
      rw [map_sub,map_sub,hs,show σ S = S from σ.commutes s,show σ D = D from σ.commutes a] at hh
      convert hh using 1
      dsimp [S,D]
      ring
  apply hsep
  apply (Ideal.mem_of_liesOver P.val p _).mpr
  convert P.val.sub_mem both.2 both.1 using 1
  dsimp [S,D]
  simp only [map_sub,map_mul,map_ofNat]
  ring

end SawinSplitting
namespace OMA.SawinAdjoinI

open NumberField Polynomial

universe u

/-- A totally real number field has a totally complex quadratic extension generated by
an algebraic integer with square minus one. Its nontrivial involution negates that integer. -/
theorem exists_quadratic_i (F : Type u) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : Algebra F K)
        (_ : Algebra.IsQuadraticExtension F K) (_ : IsTotallyComplex K)
        (i : K) (σ : K ≃ₐ[F] K),
      i^2 = -1 ∧ IsIntegral ℤ i ∧ Algebra.adjoin F {i} = ⊤ ∧
      σ i = -i ∧ ∀ z, σ (σ z) = z := by
  classical
  let w := Classical.arbitrary (InfinitePlace F)
  let e : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have hnr : Fact (∀ x : F, x ^ 2 ≠ (-1 : F) + 0 * x) := ⟨by
    intro x hx
    have h := congrArg e hx
    simp at h
    nlinarith [sq_nonneg (e x)]⟩
  let K := QuadraticAlgebra F (-1) 0
  let : Field K := inferInstanceAs (Field (QuadraticAlgebra F (-1) 0))
  let : NumberField K := NumberField.of_module_finite F K
  have hdeg : Algebra.IsQuadraticExtension F K :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (-1 : F) 0 }
  let i : K := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    change QuadraticAlgebra.omega ^ 2 = (-1 : QuadraticAlgebra F (-1) 0)
    simp [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hcomplex : IsTotallyComplex K := ⟨fun place => by
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hreal
    let emb := InfinitePlace.embedding_of_isReal hreal
    have bad := congrArg emb hi
    simp at bad
    nlinarith [sq_nonneg (emb i)]⟩
  let σ : K ≃ₐ[F] K :=
    { toFun := star
      invFun := star
      left_inv := star_involutive
      right_inv := star_involutive
      map_mul' := fun x y => by rw [star_mul,mul_comm]
      map_add' := star_add
      commutes' := fun t => by
        change star (⟨t,0⟩ : QuadraticAlgebra F (-1) 0) = ⟨t,0⟩
        simp }
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hdeg, hcomplex,
    i, σ, hi, ?_, ?_, ?_, star_involutive⟩
  · refine ⟨(X^2+C 1 : ℤ[X]),monic_X_pow_add_C _ (by decide),?_⟩
    simp [hi]
  · apply top_unique
    rintro ⟨x,y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin F {i}).add_mem ((Algebra.adjoin F {i}).algebraMap_mem _)
      ((Algebra.adjoin F {i}).smul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  · change star (QuadraticAlgebra.omega : QuadraticAlgebra F (-1) 0) = -QuadraticAlgebra.omega
    apply QuadraticAlgebra.ext <;> simp

end OMA.SawinAdjoinI

/- A quadratic extension obtained by adjoining i to a number field containing
√3 has trivial relative different. Derivatives at two primitive integral roots
put 2 and 3 in the different, and the absolute discriminant follows. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

omit [NumberField F] [NumberField K] in
private theorem adjoin_of_not_fixed (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have prime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K prime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y,rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private theorem derivative_mem (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g,rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  exact Ideal.mul_mem_right _ _ h

theorem cm_different_eq_top (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) : differentIdeal (𝓞 F) (𝓞 K) = ⊤ := by
  let t := algebraMap F K a
  have ht : t^2=3 := by simpa only [t,map_pow,map_ofNat] using congrArg (algebraMap F K) ha
  have ti : t ≠ 0 := by intro hz; rw [hz] at ht; norm_num at ht
  have ii : i ≠ 0 := by intro hz; rw [hz] at hi; norm_num at hi
  have iprim := adjoin_of_not_fixed deg σ i (by
    intro h
    apply ii
    rw [hσ] at h
    linear_combination -h / 2)
  have iint : IsIntegral ℤ i := by
    refine ⟨(X^2 - C (-1) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hi]
  let j : 𝓞 K := ⟨i,iint⟩
  have hj : j^2 = -1 := Subtype.ext hi
  have hderj : 2*j ∈ differentIdeal (𝓞 F) (𝓞 K) := by
    have h := derivative_mem (F:=F) j iprim (X^2+1) (by simp [hj])
    simpa [derivative_pow,map_ofNat] using h
  let D := differentIdeal (𝓞 F) (𝓞 K)
  have two : (2 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-j) hderj using 1
    linear_combination 2*hj
  have hr : (i*t)^2 = -3 := by rw [mul_pow,hi,ht]; norm_num
  let u := (1+i*t)/2
  have hu : u^2 = u-1 := by dsimp [u]; linear_combination hr / 4
  have huInt : IsIntegral ℤ u := by
    refine ⟨(X^2-(X-C 1) : ℤ[X]), monic_X_pow_sub (by rw [degree_X_sub_C]; norm_num), ?_⟩
    simp [hu]
  let w : 𝓞 K := ⟨u,huInt⟩
  have hw : w^2=w-1 := Subtype.ext hu
  have uprim := adjoin_of_not_fixed deg σ u (by
    intro h
    apply mul_ne_zero ii ti
    dsimp [u,t] at h ⊢
    simp only [map_div₀,map_add,map_one,map_mul,hσ,AlgEquiv.commutes,map_ofNat] at h
    linear_combination -h)
  have hderw : 2*w-1 ∈ D := by
    have h := derivative_mem (F:=F) w uprim (X^2-X+1) (by simp [hw])
    simpa [derivative_pow,map_ofNat] using h
  have three : (3 : 𝓞 K) ∈ D := by
    convert D.mul_mem_right (-(2*w-1)) hderw using 1
    linear_combination 4*hw
  apply D.eq_top_iff_one.mpr
  convert D.sub_mem three two using 1
  norm_num

theorem cm_discriminant (deg : Module.finrank F K = 2)
    (a : F) (ha : a^2=3) (i : K) (hi : i^2 = -1)
    (σ : K ≃ₐ[F] K) (hσ : σ i = -i) :
    (discr K).natAbs = (discr F).natAbs^2 := by
  simpa [cm_different_eq_top deg a ha i hi σ hσ,deg] using
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)

end OMA.SawinLocal
namespace WideSplitting
open NumberField
open scoped NumberField

theorem odd_root (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p ∈ selected) (hodd : p ≠ 2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2 = q)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (bound : P.inertiaDeg ℤ ≤ 2) :
    ∃ a : 𝓞 F, a^2+1 ∈ P ∧ 2*a ∉ P := by
  classical
  have pr : p.Prime := (prime p hp).1
  let : NeZero p := ⟨pr.ne_zero⟩
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pr
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,pr.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ideal.Quotient.field P
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P] at card
  let := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ pr.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  have mod4 : (p^(P.inertiaDeg ℤ))%4 ≠ 3 := by
    rw [Nat.pow_mod,(prime p hp).2,one_pow]
    decide
  have fieldCard : Fintype.card (𝓞 F ⧸ P) = p^(P.inertiaDeg ℤ) := Nat.card_eq_fintype_card.symm.trans card
  have can : IsSquare (-1 : 𝓞 F ⧸ P) := FiniteField.isSquare_neg_one_iff.mpr (by
    rwa [fieldCard])
  obtain ⟨x,hx⟩ := can
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a^2+1 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_add,map_pow,map_one,pow_two,← hx,neg_add_cancel]
  have a_unit : a ∉ P := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul] at hx
    exact one_ne_zero (neg_eq_zero.mp hx)
  have two_unit : (2:𝓞 F) ∉ P := by
    intro h
    have z : (2:ℤ) ∈ pI := (Ideal.mem_of_liesOver P pI (2:ℤ)).mpr (by simpa using h)
    have div : p ∣ 2 := by exact_mod_cast (Ideal.mem_span_singleton.mp z)
    exact ((Nat.dvd_prime Nat.prime_two).mp div).elim pr.ne_one hodd
  exact ⟨a,ha,fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim two_unit a_unit⟩

end WideSplitting

namespace WideSplitting
open NumberField Polynomial OMA.SawinLocal
open scoped NumberField

/-- Every prime in Sawin's prescribed list splits in the quadratic extension
obtained by adjoining a square root of minus one. The real field's small
inertia degrees and the specified square roots are the only local inputs. -/
theorem all_primes_split (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (deg : Module.finrank F K=2)
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (i : K) (hi : i^2 = -1) (σ : K ≃ₐ[F] K) (hs : σ i = -i)
    {p : ℕ} (hp : p ∈ selected) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] (bound : P.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 K))=2 := by
  let τ := RingOfIntegers.mapAlgEquiv (k:=F) σ
  suffices h : ∃ P₁ P₂ : P.primesOver (𝓞 K), P₁ ≠ P₂ by
    obtain ⟨P₁,P₂,hne⟩ := h
    exact two_primes_over_card deg P P₁ P₂ hne
  have dyadic : p ≠ 2 := by
    have := (prime p hp).2
    omega
  · obtain ⟨a,ha,hn⟩ := odd_root selected prime hp dyadic radicals P bound
    have intI : IsIntegral ℤ i := by
      refine ⟨(X^2+C 1 : ℤ[X]), monic_X_pow_add_C _ (by decide), ?_⟩
      simp [hi]
    let j : 𝓞 K := ⟨i,intI⟩
    have hj : j^2+1=0 := by
      apply Subtype.ext
      change i^2+1=0
      rw [hi,neg_add_cancel]
    have hτ : τ j = -j := Subtype.ext hs
    apply SawinSplitting.distinct_primes_of_quadratic_root P τ 0 1 a j
    · simpa using hj
    · simpa using hτ
    · simpa using ha
    · simpa using hn

end WideSplitting
namespace WideSplitting
open NumberField
open scoped NumberField
universe u

theorem cm_for_real_field (selected : List ℕ) (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    (F : Type u) [Field F] [NumberField F] [IsTotallyReal F]
    (radicals : ∀ q ∈ ([3,5,7] : List ℕ), ∃ t : F, t^2=q)
    (inertia : ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
      P.inertiaDeg ℤ ≤ 2) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      |(discr K : ℝ)| / |(discr F : ℝ)| = |(discr F : ℝ)| ∧
      ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        Nat.card (P.primesOver (𝓞 K))=2 := by
  classical
  obtain ⟨K, fld, ch, nf, alg, quad, cm, i, σ, hi, _, _, hs, _⟩ :=
    OMA.SawinAdjoinI.exists_quadratic_i F
  obtain ⟨a,ha⟩ := radicals 3 (by decide)
  have d := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have disc := OMA.SawinLocal.cm_discriminant d a ha i hi σ hs
  have eqr : |(discr K : ℝ)| = |(discr F : ℝ)|^2 := by
    simpa only [Nat.cast_pow, Nat.cast_natAbs,Int.cast_abs] using congrArg (fun n : ℕ => (n:ℝ)) disc
  have pos : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  refine ⟨K,fld,ch,nf,cm,alg,quad,?_,?_⟩
  · rw [eqr, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr pos)]
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact all_primes_split selected prime d radicals i hi σ hs hp P (inertia p hp P hP)

end WideSplitting
end ComplexExtension
section Fibers
namespace SawinNormFibers
open scoped nonZeroDivisors NumberField
open NumberField
open scoped NumberField BigOperators
open NumberField NumberField.Units

theorem sawin_unit_squares (F : Type) [Field F] [NumberField F] :
    ∃ S : Finset (𝓞 F)ˣ, S.card ≤ 2^(Module.finrank ℚ F) ∧
      ∀ x : (𝓞 F)ˣ, ∃ a ∈ S, ∃ y : (𝓞 F)ˣ, x=a*y^2 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := torsion F)
  let parity (k : ℤ) : Fin 2 := if k%2=0 then 0 else 1
  have split (u : (𝓞 F)ˣ) (k : ℤ) :
      u^k = u^(parity k).val*(u^(k/2))^2 := by
    rw [← zpow_natCast u (parity k).val,←zpow_natCast (u^(k/2)) 2, ←zpow_mul, ←zpow_add]
    congr 1
    dsimp [parity]; split <;> simp_all <;> omega
  let rep (p : Fin 2 × (Fin (rank F) → Fin 2)) : (𝓞 F)ˣ :=
    (g.val)^p.1.val * ∏ i, (fundSystem F i)^(p.2 i).val
  refine ⟨Finset.univ.image rep,Finset.card_image_le.trans ?_,?_⟩
  · have r : rank F + 1 ≤ Module.finrank ℚ F := by
      unfold rank
      have h := InfinitePlace.card_add_two_mul_card_eq_rank F
      have c := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
      have pos := Module.finrank_pos (R := ℚ) (M := F)
      omega
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) r
  · intro x
    obtain ⟨⟨z,e⟩,hx,_⟩ := exist_unique_eq_mul_prod F x
    obtain ⟨j,hj⟩ := hg z
    let p : Fin 2 × (Fin (rank F) → Fin 2) := (parity j,fun i => parity (e i))
    refine ⟨rep p,Finset.mem_image_of_mem _ (Finset.mem_univ _),
        g.val^(j/2) * ∏ i, (fundSystem F i)^(e i / 2),?_⟩
    have zz : z.val = g.val^j := congrArg Subtype.val hj.symm
    rw [hx]; change z.val * (∏ i, fundSystem F i ^ e i) = _
    rw [zz,split _ j]; simp_rw [split (fundSystem F _) (e _)]
    rw [Finset.prod_mul_distrib,Finset.prod_pow,mul_pow]
    dsimp [rep,p]
    exact mul_mul_mul_comm _ _ _ _

open scoped nonZeroDivisors NumberField
open NumberField FractionalIdeal

theorem sawin_principal (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (I J : (Ideal (𝓞 K))⁰) (hc : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (hn : Ideal.relNorm (𝓞 F) I.val = Ideal.relNorm (𝓞 F) J.val) :
    ∃ b : K, b ≠ 0 ∧ spanSingleton (𝓞 K)⁰ b * I.val = (J.val : FractionalIdeal (𝓞 K)⁰ K) ∧
      ∃ u : (𝓞 F)ˣ, Algebra.norm F b = algebraMap (𝓞 F) F (u : 𝓞 F) := by
  obtain ⟨x,y,hx,hy,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  have hy' : y ∈ (𝓞 K)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hy
  let b := IsLocalization.mk' K x ⟨y,hy'⟩
  have byx : b=algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y := IsFractionRing.mk'_eq_div _
  have xi : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have nz (t : 𝓞 K) (ht : t ≠ 0) : algebraMap (𝓞 K) K t ≠ 0 := fun eq => ht (xi (eq.trans (map_zero _).symm))
  refine ⟨b,by rw [byx]; exact div_ne_zero (nz x hx) (nz y hy),
    (FractionalIdeal.mk'_mul_coeIdeal_eq_coeIdeal K hy').mpr h,?_⟩
  let N := Algebra.intNorm (𝓞 F) (𝓞 K)
  have jnz : Ideal.relNorm (𝓞 F) J.val ≠ 0 :=
    fun eq => mem_nonZeroDivisors_iff_ne_zero.mp J.property (Ideal.relNorm_eq_bot_iff.mp eq)
  have eq : Ideal.span {N x} * Ideal.relNorm (𝓞 F) J.val = Ideal.span {N y} * Ideal.relNorm (𝓞 F) J.val := by
    simpa [N,hn] using congrArg (Ideal.relNorm (𝓞 F)) h
  have assoc := Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ jnz eq)
  obtain ⟨u,hu⟩ := assoc.symm
  refine ⟨u,?_⟩
  have bridge (z : 𝓞 K) : Algebra.norm F (algebraMap (𝓞 K) K z) = algebraMap (𝓞 F) F (N z) := by
    exact (Algebra.algebraMap_intNorm (L := K) ..).symm
  rw [byx,div_eq_mul_inv,map_mul,Algebra.norm_inv,bridge,bridge,←hu,map_mul]
  have fnz : algebraMap (𝓞 F) F (N y) ≠ 0 := by
    rw [←bridge]; exact fun h => hy ((Algebra.norm_eq_zero_iff.mp h) |> fun h => xi (h.trans (map_zero _).symm))
  field_simp

open scoped Classical NumberField nonZeroDivisors
open NumberField FractionalIdeal Finset

theorem sawin_heavy {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (f : A → B) : ∃ a : A, Fintype.card A ≤ Fintype.card B * Fintype.card {i // f i = f a} := by
  classical
  let size (b : B) := (Finset.univ.filter (fun i : A => f i=b)).card
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset A) (fun i => size (f i)) Finset.univ_nonempty
  have bound (b : B) : size b ≤ size (f a) := by
    by_cases h : ∃ i, f i=b
    · obtain ⟨i,rfl⟩ := h; exact ha i (Finset.mem_univ _)
    · have : ∀ i, f i ≠ b := fun i hi => h ⟨i,hi⟩
      simp [size,this]
  refine ⟨a,?_⟩
  have eq : Fintype.card A = ∑ b : B, size b := Finset.card_eq_sum_card_fiberwise (by simp)
  rw [eq,Fintype.card_subtype]
  simpa [size] using Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun i _ => bound i)

theorem sawin_span_unit (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (u : (𝓞 F)ˣ) : spanSingleton (𝓞 K)⁰ (algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)))=1 := by
  let v : (𝓞 K)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 K)) u
  have eq : algebraMap F K (algebraMap (𝓞 F) F (u:𝓞 F)) = algebraMap (𝓞 K) K (v : 𝓞 K) := by
    change _ = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (u:𝓞 F))
    rw [←IsScalarTower.algebraMap_apply, ←IsScalarTower.algebraMap_apply]
  rw [eq,← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr v.isUnit]
  rfl

theorem sawin_factor_units (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {I J : Ideal (𝓞 K)} (b : K)
    (nz : b ≠ 0) (eq : spanSingleton (𝓞 K)⁰ b * I = (J : FractionalIdeal (𝓞 K)⁰ K))
    (a y : (𝓞 F)ˣ) (hn : Algebra.norm F b = algebraMap (𝓞 F) F (a*y^2 : (𝓞 F)ˣ)) :
    ∃ t : K, t ≠ 0 ∧ spanSingleton (𝓞 K)⁰ t * I = (J : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a : 𝓞 F) := by
  let v := algebraMap (𝓞 F) F ((y⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have vu : IsUnit v := (y⁻¹).isUnit.map _
  refine ⟨algebraMap F K v * b,mul_ne_zero (vu.map (algebraMap F K)).ne_zero nz,?_,?_⟩
  · rw [←spanSingleton_mul_spanSingleton, sawin_span_unit F K y⁻¹,one_mul,eq]
  · rw [map_mul,Algebra.norm_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two F K,hn]
    dsimp [v]
    let φ := (algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom (𝓞 F))
    change (φ y⁻¹)^2 * φ (a*y^2)=φ a
    rw [←map_pow,←map_mul]; apply congrArg φ; simp [mul_comm, mul_assoc]

open scoped NumberField nonZeroDivisors
open NumberField FractionalIdeal

theorem sawin_signs (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {D : Type*} [Fintype D] (s : D)
    (I : Ideal (𝓞 K)) (J : D → Ideal (𝓞 K)) (inj : Function.Injective J)
    (t : D → K) (nz : ∀ j, t j ≠ 0)
    (moves : ∀ j, spanSingleton (𝓞 K)⁰ (t j) * I = (J j : FractionalIdeal (𝓞 K)⁰ K))
    (norm : ∀ j, Algebra.norm F (t j) = Algebra.norm F (t s)) :
    ∃ B : Finset K, 2*Fintype.card D = B.card ∧
      ∀ β ∈ B, (∀ a ∈ J s, ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧
        Algebra.norm F β=1 := by
  classical
  let q (p : D × Bool) := (if p.2 then -1 else 1 : K) * (t p.1 / t s)
  have signspan (b : Bool) : spanSingleton (𝓞 K)⁰ (if b then -1 else 1 : K)=1 := by
    cases b
    · simp [spanSingleton_one]
    · change spanSingleton (𝓞 K)⁰ (-1 : K) = 1
      rw [show (-1 : K)=algebraMap (𝓞 K) K (-1) by simp,←coeIdeal_span_singleton,
          Ideal.span_singleton_eq_top.mpr (by simp)]
      rfl
  have scale (p : D × Bool) : spanSingleton (𝓞 K)⁰ (q p) * (J s : FractionalIdeal (𝓞 K)⁰ K) = J p.1 := by
    dsimp [q]
    rw [←spanSingleton_mul_spanSingleton, signspan,one_mul, ←moves s,←mul_assoc,
      spanSingleton_mul_spanSingleton,div_mul_cancel₀ _ (nz s),moves]
  have qi : Function.Injective q := by
    intro u v eq
    have eq' := (scale u).symm.trans ((congrArg (fun b => spanSingleton (𝓞 K)⁰ b * (J s : FractionalIdeal (𝓞 K)⁰ K)) eq).trans (scale v))
    have same := inj (FractionalIdeal.coeIdeal_inj.mp eq')
    apply Prod.ext same
    obtain ⟨i,b⟩ := u; obtain ⟨j,c⟩ := v
    change i=j at same; subst j
    have ne := div_ne_zero (nz i) (nz s)
    cases b <;> cases c <;> simp_all [q,neg_eq_self]
    exact (div_ne_zero (nz i) (nz s)) (neg_eq_self.mp eq.symm)
  refine ⟨Finset.univ.image q,by rw [Finset.card_image_of_injective _ qi]; simp [mul_comm],?_⟩
  intro β hβ
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hβ
  constructor
  · intro a ha
    have mem : q p * algebraMap (𝓞 K) K a ∈ (J p.1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [←scale p]
      exact mem_singleton_mul.mpr ⟨_,mem_coeIdeal_of_mem _ ha,rfl⟩
    obtain ⟨b,_,hb⟩ := (mem_coeIdeal _).mp mem
    exact ⟨b,hb⟩
  · have nn : Algebra.norm F (t s) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (nz s)
    have signnorm (b : Bool) : Algebra.norm F (if b then -1 else 1 : K)=1 := by
      cases b
      · simp
      · change Algebra.norm F (-1:K)=1
        rw [show (-1:K)=algebraMap F K (-1) by simp, Algebra.norm_algebraMap,
          Algebra.IsQuadraticExtension.finrank_eq_two F K]; norm_num
    dsimp only [q]; rw [map_mul,signnorm,one_mul,div_eq_mul_inv,map_mul,Algebra.norm_inv,norm p.1,mul_inv_cancel₀ nn]

end SawinNormFibers
open SawinNormFibers
open scoped Classical nonZeroDivisors NumberField
open NumberField FractionalIdeal

theorem absolute_fibers (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (L : Finset (Ideal (𝓞 K))) (nonempty : L.Nonempty) (nz : ∀ I ∈ L, I ≠ ⊥)
    (hn : ∀ I ∈ L, ∀ J ∈ L, Ideal.relNorm (𝓞 F) I = Ideal.relNorm (𝓞 F) J) :
    ∃ J₀ ∈ L, ∃ B : Finset K,
      (∀ β ∈ B, (∀ a ∈ J₀, ∃ b : 𝓞 K,
        algebraMap (𝓞 K) K b = β * algebraMap (𝓞 K) K a) ∧ Algebra.norm F β = 1) ∧
      L.card ≤ B.card * 2 ^ Module.finrank ℚ F * classNumber K := by
  classical
  let A := {j // j ∈ L}
  let : Nonempty A := nonempty.to_subtype
  let ideal (j : A) : (Ideal (𝓞 K))⁰ := ⟨j.val,mem_nonZeroDivisors_iff_ne_zero.mpr (nz _ j.property)⟩
  let c (j : A) := ClassGroup.mk0 (ideal j)
  obtain ⟨j₀,hclass⟩ := sawin_heavy c
  let E := {j : A // c j = c j₀}
  let e₀ : E := ⟨j₀,rfl⟩
  let : Nonempty E := ⟨e₀⟩
  have cls (i : E) : c j₀ = c i.val := i.property.symm
  obtain ⟨S,size,cover⟩ := sawin_unit_squares F
  have witness (i : E) : ∃ a : S, ∃ t : K, t ≠ 0 ∧
      spanSingleton (𝓞 K)⁰ t * (ideal j₀).val = ((ideal i.val).val : FractionalIdeal (𝓞 K)⁰ K) ∧
      Algebra.norm F t = algebraMap (𝓞 F) F (a.val : 𝓞 F) := by
    obtain ⟨b,hb,move,u,nu⟩ := sawin_principal F K (ideal j₀) (ideal i.val) (cls i) (hn _ j₀.property _ i.val.property)
    obtain ⟨a,ha,y,hu⟩ := cover u
    rw [hu] at nu
    exact ⟨⟨a,ha⟩,sawin_factor_units F K b hb move a y nu⟩
  choose label t ht mt nt using witness
  obtain ⟨e,hsquare⟩ := sawin_heavy label
  let D := {j : E // label j = label e}
  let root : D := ⟨e,rfl⟩
  let J (j : D) : Ideal (𝓞 K) := j.val.val.val
  have ji : Function.Injective J := fun i j h => Subtype.ext (Subtype.ext (Subtype.ext h))
  obtain ⟨B,count,good⟩ := sawin_signs F K root (ideal j₀).val J ji (fun j => t j.val)
    (fun j => ht j.val) (fun j => mt j.val) (fun j => by rw [nt,nt,j.property])
  refine ⟨J root,root.val.val.property,B,good,?_⟩
  have mass : L.card ≤ classNumber K * (S.card * Fintype.card D) := by
    have first : L.card ≤ classNumber K * Fintype.card E := by
      have ca : Nat.card A = L.card := by simp [Nat.card_eq_fintype_card,A]
      simpa only [classNumber,←Nat.card_eq_fintype_card,ca,E] using hclass
    have second : Fintype.card E ≤ S.card * Fintype.card D := by
      have cb : Nat.card S = S.card := by simp [Nat.card_eq_fintype_card]
      simpa only [←Nat.card_eq_fintype_card,cb,D] using hsquare
    exact first.trans (Nat.mul_le_mul_left _ second)
  calc
    _ ≤ classNumber K * (S.card * Fintype.card D) := mass
    _ = Fintype.card D * S.card * classNumber K := by ring
    _ ≤ B.card * 2 ^ Module.finrank ℚ F * classNumber K := by
      have h : Fintype.card D ≤ B.card := by omega
      gcongr
end Fibers

namespace SawinWide
open NumberField EuclideanGeometry Real Module Filter
open scoped EuclideanGeometry NumberField

theorem gain_per_degree (d : ℕ) (s : ℝ) (large : (5:ℝ)^(188*d) ≤ s * 89202980794122492566142873090593446023921664^d) :
    (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d ≤ (1 - 1/72 : ℝ)^(2*d) * s := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 89202980794122492566142873090593446023921664^d)
  rw [mul_assoc, ← mul_pow]
  calc
    _ ≤ ((1 - 1/72 : ℝ)^2 * 5^188)^d :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (1 - 1/72 : ℝ)^(2*d) * 5^(188*d) := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

theorem gain_absorbs_two {d : ℕ} (hd : 1 ≤ d) :
    2 * (10889035741470030830827987437816582766592 : ℝ)^(2*d) ≤ 1897137590064188545819787018382342682267975428761855001222473056385648716020711424^d := by
  rw [pow_mul, ← le_div_iff₀ (by positivity), ← div_pow]
  exact le_trans (by norm_num : (2 : ℝ) ≤ (1897137590064188545819787018382342682267975428761855001222473056385648716020711424 / 10889035741470030830827987437816582766592^2)^1)
    (pow_le_pow_right₀ (by norm_num) hd)

theorem finite_bound {cost : ℝ} (cost_pos : 0 < cost) (cost_lt : cost ^ ((1:ℝ)/70) < (2:ℝ)^133) {d : ℕ} (hd : 1 ≤ d) (U : Finset ℝ²) (pos : 0 < U.card)
    (size : (U.card : ℝ) ≤ cost ^ (2*d))
    (density : (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d * U.card ≤ 2 * (unitDistNum U : ℝ)) :
    (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^d ≤ U.card ∧
    (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) := by
  have hpos : 0 < (U.card : ℝ) := by exact_mod_cast pos
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    refine density.trans ?_
    have hb := unitDistNum_le_choose_two U
    rw [Nat.choose_two_right] at hb
    have h : 2 * unitDistNum U ≤ U.card * U.card :=
      (Nat.mul_le_mul_left 2 hb).trans ((Nat.mul_div_le _ 2).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    exact_mod_cast h
  · have hpow : (U.card : ℝ) ^ ((1:ℝ)/70) ≤ (10889035741470030830827987437816582766592:ℝ)^(2*d) := by
      calc
        _ ≤ (cost ^ (2*d)) ^ ((1:ℝ)/70) :=
          Real.rpow_le_rpow hpos.le size (by norm_num)
        _ = (cost ^ ((1:ℝ)/70)) ^ (2*d) := by
          rw [← Real.rpow_natCast_mul cost_pos.le, mul_comm, Real.rpow_mul_natCast cost_pos.le]
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg cost_pos.le _) (by
          simpa only [show (2:ℝ)^133 = 10889035741470030830827987437816582766592 by norm_num] using cost_lt.le) _
    have hm : (unitDistNum U : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) :=
      Nat.cast_le.mpr (le_csSup (Erdos90.unitDistanceCounts_BddAbove _) ⟨U,rfl,rfl⟩)
    refine le_trans ?_ hm
    rw [Real.rpow_add hpos, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 2)).trans
        (gain_absorbs_two hd)) hpos.le
    linarith [h.trans density]

theorem field_bound (selected : List ℕ) (nodup : selected.Nodup) (len : selected.length = 376)
    (prime : ∀ p ∈ selected, p.Prime ∧ p % 4 = 1)
    (small : 144 * selected.prod ^ 2 + 1 < (2^133)^70) (F K : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K]
    (hd : 1 ≤ finrank ℚ F)
    (split : ∀ p ∈ selected, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2 ∧ Nat.card (P.primesOver (𝓞 K)) = 2)
    (classes : (classNumber K : ℝ) ≤ 44601490397061246283071436545296723011960832 ^ finrank ℚ F) :
    ∃ U : Finset ℝ², (1897137590064188545819787018382342682267975428761855001222473056385648716020711424:ℝ)^finrank ℚ F ≤ U.card ∧
      (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ) := by
  let S := selected.toFinset
  have card_S : S.card = 376 := (List.toFinset_card_of_nodup nodup).trans len
  let cost : ℝ := 144 * (∏ p ∈ S, (p : ℝ)^2) + 1
  have cost_pos : 0 < cost := by unfold cost; positivity
  have cost_lt : cost ^ ((1:ℝ)/70) < (2:ℝ)^133 := by
    apply lt_of_pow_lt_pow_left₀ 70 (by positivity)
    rw [← Real.rpow_mul_natCast cost_pos.le, show (1:ℝ)/70 * (70:ℕ) = 1 by norm_num,
      Real.rpow_one]
    unfold cost
    rw [Finset.prod_pow, ← Nat.cast_prod, List.prod_toFinset _ nodup]
    rw [show selected.map (fun i => i) = selected by simp]
    exact_mod_cast small
  let d := finrank ℚ F
  have hd1 : 1 ≤ d := by unfold d; omega
  have primes : ∀ p ∈ S, p.Prime ∧ 1 ≤ (1:ℕ) ∧ 1 ≤ (2:ℕ) ∧ 1 ≤ (4:ℕ) :=
    fun p hp => ⟨(prime p (List.mem_toFinset.mp hp)).1,le_rfl,by decide,by decide⟩
  have ideals := H4Proof.h4_aux F K hd1 S (fun _ => 1) (fun _ => 2) (fun _ => 4)
    (89202980794122492566142873090593446023921664^d) (by positivity) primes (fun p hp => split p (List.mem_toFinset.mp hp))
  have packed := ideals (by
    intro L inh nz same
    obtain ⟨J,hJ,B,ok,bound⟩ := absolute_fibers F K L inh nz same
    refine ⟨J,hJ,B,ok,?_⟩
    have rb : (L.card : ℝ) ≤ (B.card : ℝ) * 2^d * classNumber K := by exact_mod_cast bound
    refine rb.trans ((mul_le_mul_of_nonneg_left classes (by positivity)).trans ?_)
    change _ * (44601490397061246283071436545296723011960832 : ℝ)^d ≤ _
    rw [show (89202980794122492566142873090593446023921664:ℝ) = 2 * 44601490397061246283071436545296723011960832 by norm_num, mul_pow]
    exact le_of_eq (by ring))
  obtain ⟨Λ,ρ,π₀,V,hρ,hΛ,inj,hV,hπ,costV,many⟩ := packed
  obtain ⟨U,pos,size,dens⟩ := O1SawinH1.lattice d hd1 72 (by norm_num) Λ ρ hρ hΛ π₀ inj V hV hπ
  have hcost : ρ⁻¹ ≤ ∏ p ∈ S, (p:ℝ)^2 := by
    refine costV.trans (le_of_eq (Finset.prod_congr rfl ?_))
    intro p _
    rw [show ((4:ℕ):ℝ) / (2 * ((1:ℕ):ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hm : (5:ℝ)^(188*d) ≤ (V.card : ℝ) * 89202980794122492566142873090593446023921664^d := by
    refine le_trans (le_of_eq ?_) many
    rw [Finset.prod_const, card_S, ← Real.rpow_mul_natCast (by positivity)]
    rw [← Real.rpow_natCast (5:ℝ) (188*d)]
    congr 1
    · norm_num
    · unfold d
      push_cast
      ring
  refine ⟨U, finite_bound cost_pos cost_lt hd U pos (size.trans ?_) ?_⟩
  · apply pow_le_pow_left₀ (by positivity)
    unfold cost
    rw [div_eq_mul_inv, show (2:ℝ)*72 = 144 by norm_num]
    gcongr
  · exact (mul_le_mul_of_nonneg_right (gain_per_degree d _ hm)
      (Nat.cast_nonneg U.card)).trans dens

end SawinWide

open NumberField Module Real

theorem OMA.r3finite : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H3 := by
  intro S nodup len prime small F _ _ _ root rad loc
  obtain ⟨K,fK,cK,nK,tK,alg,quad,disc,primes⟩ := WideSplitting.cm_for_real_field S prime F rad
    (fun p hp P hP => (loc p hp P hP).2)
  have rank : finrank ℚ K = 2 * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K, mul_comm]
  have pos : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
  have bound : √|(discr K : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ F := by
    rw [(div_eq_iff (abs_ne_zero.mpr pos)).mp disc, ← sq, Real.sqrt_sq (abs_nonneg _)]
    exact root
  have h := SawinClass.class_bound K _ rank bound
  rw [show (2:ℝ)^145 = 44601490397061246283071436545296723011960832 by norm_num] at h
  rw [show (2:ℝ)^270 = 1897137590064188545819787018382342682267975428761855001222473056385648716020711424 by
    rw [show (270:ℕ) = 135 + 135 by rfl, pow_add]; norm_num]
  exact SawinWide.field_bound S nodup len prime small F K Module.finrank_pos
    (fun p hp P hP => ⟨(loc p hp P hP).1,(loc p hp P hP).2,primes p hp P hP⟩) h
end

section
namespace SawinFinite
theorem from_tower (tower : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H1) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.main tower OMA.r3base OMA.r3finite

end SawinFinite
end

section
/-!
A finite-dimensional Golod–Shafarevich argument. For a minimal presentation
the first differential takes each filtration level onto the next one.
The relation map raises the filtration at least once. Rank–nullity on the
two maps suffices, with no infinite series or profinite completion.
-/
namespace SawinGS
open Module LinearMap

theorem growth_contradiction {d r N : ℕ} (hd : 2 ≤ d) (hr : 4*r ≤ d^2)
    (a : ℕ → ℕ) (zero : a 0 = 0) (pos : 0 < a 1) (bound : ∀ n, a n ≤ N)
    (step : ∀ n, d * a (n+1) + 1 ≤ a (n+2) + r * a n) : False := by
  have grow (n : ℕ) : d * a n + 2 ≤ 2 * a (n+1) := by
    induction n with
    | zero => rw [zero,mul_zero,zero_add,zero_add]; exact Nat.le_mul_of_pos_right 2 pos
    | succ n ih =>
      have s := step n
      have le : 2 * r * a n ≤ d * a (n+1) := by
        have x := Nat.mul_le_mul_right (a n) hr
        have y := Nat.mul_le_mul_left d ih
        nlinarith only [x,y,Nat.zero_le d]
      change d * a (n+1) + 2 ≤ 2 * a (n+2)
      nlinarith only [s,le]
  have lower (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have t := grow n
      have := Nat.mul_le_mul_right (a n) hd
      omega
  exact (Nat.not_succ_le_self N) ((lower (N+1)).trans (bound _))

theorem rank_budget {t s d r : ℕ} (count : 4*(t+s+1) ≤ (t-1)^2)
    (lo : t-1 ≤ d) (hi : r ≤ d+s+2) : 2 ≤ d ∧ 4*r ≤ d^2 := by
  have h : 4 ≤ t-1 := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (show t-1 ≤ 3 by omega) 2
    have h2 : 2 ≤ t := by
      by_contra! h2
      have z : t-1 = 0 := by omega
      rw [z] at count
      omega
    omega
  constructor
  · omega
  · have key := Nat.mul_le_mul (Nat.sub_le_sub_right lo 2) (Nat.sub_le_sub_right lo 2)
    have eq : t - 1 - 2 + 2 = t - 1 := by omega
    have eq' : d - 2 + 2 = d := by omega
    have et : t = (t-1) + 1 := by omega
    nlinarith

section Linear
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]

theorem map_dim (f : A →ₗ[k] B) (V : Submodule k A) :
    finrank k (V.map f) + finrank k (V ⊓ f.ker : Submodule k A) = finrank k V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

theorem pi_dim (n : ℕ) (V : Submodule k A) :
    finrank k (Submodule.pi Set.univ (fun _ : Fin n => V)) = n * finrank k V := by
  let e : (Submodule.pi Set.univ (fun _ : Fin n => V)) ≃ₗ[k] (Fin n → V) :=
    { toFun := fun x i => ⟨x.val i, Submodule.mem_pi.mp x.property i (Set.mem_univ i)⟩
      invFun := fun y => ⟨fun i => (y i).val, Submodule.mem_pi.mpr fun i _ => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

theorem map_loss (g : A →ₗ[k] B) (V : Submodule k A) :
    finrank k g.range + finrank k V ≤ finrank k (V.map g) + finrank k A := by
  have h := map_dim g V
  have h' := g.finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono (show V ⊓ g.ker ≤ g.ker from inf_le_right)
  omega

theorem filtered_relation_bound {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[k] A) (g : (Fin r → A) →ₗ[k] (Fin d → A))
    (ex : f.ker = g.range) (V : ℕ → Submodule k A)
    (top : V 0 = ⊤) (proper : V 1 ≠ ⊤)
    (first : ∀ n, (Submodule.pi Set.univ (fun _ : Fin d => V n)).map f = V (n+1))
    (second : ∀ n, (Submodule.pi Set.univ (fun _ : Fin r => V n)).map g ≤
      Submodule.pi Set.univ (fun _ : Fin d => V (n+1))) :
    d^2 < 4*r := by
  by_contra! hr
  let a (n : ℕ) := finrank k (A ⧸ V n)
  have dim (n : ℕ) : a n + finrank k (V n) = finrank k A :=
    (V n).finrank_quotient_add_finrank
  have init : a 0 = 0 := by
    have h := dim 0
    rw [top, finrank_top] at h
    omega
  have pos : 0 < a 1 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top] at h
    have := dim 1
    omega
  have rank (j : ℕ) : finrank k (Fin j → A) = j * finrank k A := by
    rw [Module.finrank_pi_fintype]; simp
  have initial := f.finrank_range_add_finrank_ker
  have fst := first 0
  rw [top, Submodule.pi_top, Submodule.map_top, zero_add] at fst
  rw [fst, ex, rank] at initial
  refine growth_contradiction (N := finrank k A) hd hr a init pos (fun n => ?_) ?_
  · have := dim n
    omega
  intro n
  let X := Submodule.pi Set.univ (fun _ : Fin d => V (n+1))
  let Y := Submodule.pi Set.univ (fun _ : Fin r => V n)
  have h := map_dim f X
  rw [show X.map f = V (n+2) from first (n+1), ex, show finrank k X = _ from pi_dim d (V (n+1))] at h
  have q := map_loss g Y
  rw [show finrank k Y = _ from pi_dim r (V n), rank] at q
  have inc : Y.map g ≤ X ⊓ g.range := le_inf (second n)
    ((Submodule.map_mono le_top).trans_eq (Submodule.map_top g))
  have m := Submodule.finrank_mono inc
  have left := congrArg (d * ·) (dim (n+1))
  have right := congrArg (r * ·) (dim n)
  simp only [Nat.mul_add] at left right
  have u := dim 1
  have v := dim (n+2)
  linarith only [initial,h,q,m,left,right,u,v,pos]

end Linear

end SawinGS
end

section
namespace SawinGS
open Module LinearMap
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem entries_mul {d : ℕ} (f : (Fin d → A) →ₗ[A] A)
    (W I : Submodule k A) (hi : ∀ x, f x ∈ I)
    (x : Fin d → A) (hx : ∀ i, x i ∈ W) : f x ∈ W * I := by
  have decomp : (∑ i, x i • (Pi.single i (1:A) : Fin d → A)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  exact Submodule.mul_mem_mul (hx i) (hi _)

theorem algebra_relation_bound (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A]
    {d r : ℕ} (hd : 2 ≤ d)
    (f : (Fin d → A) →ₗ[A] A) (g : (Fin r → A) →ₗ[A] (Fin d → A))
    (ex : f.ker = g.range) (proper : (1:A) ∉ f.range)
    (right : ∀ x y, f x * y ∈ f.range)
    (minimal : ∀ x ∈ f.ker, ∀ i, x i ∈ f.range) : d^2 < 4*r := by
  let I := (f.restrictScalars k).range
  let V (n : ℕ) : Submodule k A := ⊤ * I^n
  have init : V 0 = ⊤ := by simp [V]
  have next (n : ℕ) : V (n+1) = V n * I := by unfold V; rw [pow_succ,mul_assoc]
  have closed (n : ℕ) (x : A) (hx : x ∈ V n) (y : A) : x * y ∈ V n := by
    cases n with
    | zero => rw [init]; trivial
    | succ n =>
      rw [next] at hx ⊢
      refine Submodule.mul_induction_on (C := fun z => z * y ∈ V n * I) hx ?_ ?_
      · intro a ha b hb
        obtain ⟨z,rfl⟩ := hb
        rw [mul_assoc a]
        exact Submodule.mul_mem_mul (M := V n) (N := I) ha (right z y)
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
  have first (n : ℕ) :
      (Submodule.pi Set.univ (fun _ : Fin d => V n)).map (f.restrictScalars k) = V (n+1) := by
    rw [next]
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact entries_mul f (V n) I (fun t => ⟨t,rfl⟩) x (fun i => Submodule.mem_pi.mp hx i trivial)
    · apply Submodule.mul_le.mpr
      rintro a ha _ ⟨x,rfl⟩
      refine ⟨a • x, Submodule.mem_pi.mpr (fun i _ => closed n a ha (x i)), ?_⟩
      exact map_smul f a x
  refine filtered_relation_bound hd (f.restrictScalars k) (g.restrictScalars k) ?_ V init ?_ first ?_
  · rw [ker_restrictScalars, range_restrictScalars, ex]
  · have eq := first 0
    rw [init,Submodule.pi_top,Submodule.map_top,zero_add] at eq
    intro h
    apply proper
    change (1:A) ∈ (f.restrictScalars k).range
    rw [eq,h]
    trivial
  intro n
  rintro _ ⟨x,hx,rfl⟩
  apply Submodule.mem_pi.mpr
  intro i _
  rw [next]
  let fi : (Fin r → A) →ₗ[A] A := (LinearMap.proj i).comp g
  exact entries_mul fi (V n) I (fun y => minimal (g y) (by rw [ex]; exact ⟨y,rfl⟩) i)
    x (fun j => Submodule.mem_pi.mp hx j trivial)

end SawinGS
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
abbrev K := ZMod 2
abbrev RingOf (G : Type) [Group G] := MonoidAlgebra K G

variable {G : Type} [Group G]
def aug (G : Type) [Group G] : RingOf G →ₐ[K] K := MonoidAlgebra.lift K K G 1

theorem aug_of (g : G) : aug G (MonoidAlgebra.of K G g) = 1 := by
  rw [aug,MonoidAlgebra.lift_of]; rfl

variable (G) (V : Type) [AddCommGroup V] [Module K V] [Module (RingOf G) V]

def invariantDual : Submodule K (Dual K V) where
  carrier := {φ | ∀ (a : RingOf G) (x : V), φ (a • x) = aug G a * φ x}
  add_mem' := by
    intro f g hf hg a x
    simp only [LinearMap.add_apply,hf a x,hg a x,mul_add]
  zero_mem' := by intro a x; simp
  smul_mem' := by
    intro b φ h a x
    simp only [LinearMap.smul_apply, smul_eq_mul, h a x]
    ring

variable {G V} [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]

theorem invariant_iff (φ : Dual K V) :
    φ ∈ invariantDual G V ↔ ∀ (g : G) (x : V), φ (MonoidAlgebra.of K G g • x) = φ x := by
  constructor
  · intro h g x
    rw [h,aug_of,one_mul]
  intro h a x
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h,aug_of,one_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_mul]
  | smul c a ha => rw [smul_assoc,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

variable [FiniteDimensional K V]

theorem invariant_separator (pgroup : IsPGroup 2 G) (U : Submodule (RingOf G) V) (proper : U ≠ ⊤) :
    ∃ φ : invariantDual G V, φ ≠ 0 ∧ ∀ x ∈ U, φ.val x = 0 := by
  classical
  let W := U.restrictScalars K
  let D := W.dualAnnihilator
  have proper' : W ≠ ⊤ := fun h => proper (top_unique fun x _ =>
    show x ∈ W from h.symm ▸ (show x ∈ (⊤ : Submodule K V) from trivial))
  have dim : 0 < finrank K D := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper')
    rw [finrank_top] at h
    have eq : finrank K W + finrank K D = finrank K V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  have card : Nat.card D = 2 ^ finrank K D := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  letI : Finite D := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  let act (g : G) (φ : D) : D :=
    ⟨{ toFun := fun x => φ.val (MonoidAlgebra.of K G g⁻¹ • x)
       map_add' := by intros; rw [smul_add,map_add]
       map_smul' := by
         intro c x
         rw [← smul_comm c, map_smul]; rfl },
     by
       apply (Submodule.mem_dualAnnihilator _).mpr
       intro x hx
       exact (Submodule.mem_dualAnnihilator _).mp φ.property _ (U.smul_mem _ hx)⟩
  letI : MulAction G D :=
    { smul := act
      one_smul := by
        intro φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (1:G)⁻¹ • x) = φ.val x
        rw [inv_one,map_one,one_smul]
      mul_smul := by
        intro g h φ
        apply Subtype.ext
        ext x
        change φ.val (MonoidAlgebra.of K G (g*h)⁻¹ • x) =
          φ.val (MonoidAlgebra.of K G h⁻¹ • MonoidAlgebra.of K G g⁻¹ • x)
        rw [mul_inv_rev,map_mul,mul_smul] }
  have hz : (0:D) ∈ MulAction.fixedPoints G D := by
    intro g
    apply Subtype.ext
    ext x
    rfl
  obtain ⟨φ,hfix,ne⟩ := pgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
    (by rw [card]; exact dvd_pow_self _ dim.ne') hz
  have hφ : φ.val ∈ invariantDual G V := by
    apply (invariant_iff _).mpr
    intro g x
    have eq := congrArg (fun t : D => t.val x) (hfix g⁻¹)
    change φ.val (MonoidAlgebra.of K G (g⁻¹)⁻¹ • x) = φ.val x at eq
    rwa [inv_inv] at eq
  refine ⟨⟨φ.val,hφ⟩, fun h => ne (Subtype.ext ?_),
    fun x hx => (Submodule.mem_dualAnnihilator _).mp φ.property x hx⟩
  exact (congrArg Subtype.val h).symm

end SawinGS

end
end

section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] (V : Type) [AddCommGroup V] [Module K V]
  [Module (RingOf G) V] [IsScalarTower K (RingOf G) V] [SMulCommClass K (RingOf G) V]
  [FiniteDimensional K V]

theorem free_cover (pgroup : IsPGroup 2 G) :
    ∃ f : (Fin (finrank K (invariantDual G V)) → RingOf G) →ₗ[RingOf G] V,
      Function.Surjective f ∧ ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
  classical
  let D := invariantDual G V
  let d := finrank K D
  let b := Module.finBasis K D
  have vectors (i : Fin d) : ∃ v : V, ∀ φ : D, φ.val v = b.repr φ i := by
    obtain ⟨ψ,hψ⟩ := (Subspace.dualRestrict_surjective (W := D)) (b.coord i)
    obtain ⟨v,hv⟩ := (Module.evalEquiv K V).surjective ψ
    refine ⟨v,fun φ => ?_⟩
    rw [← hv] at hψ
    exact LinearMap.congr_fun hψ φ
  choose v hv using vectors
  let f := Fintype.linearCombination (RingOf G) v
  refine ⟨f, LinearMap.range_eq_top.mp ?_, ?_⟩
  · by_contra bad
    obtain ⟨φ,nz,van⟩ := invariant_separator pgroup f.range bad
    apply nz
    apply b.ext_elem
    intro i
    rw [← hv i, map_zero, Finsupp.zero_apply]
    apply van
    exact ⟨Pi.single i 1, by simp [f, Fintype.linearCombination_apply_single]⟩
  · intro x hx i
    have eq := congrArg (b i).val (LinearMap.mem_ker.mp hx)
    rw [map_zero, show f x = ∑ j, x j • v j from Fintype.linearCombination_apply _ _ _, map_sum] at eq
    have term (j : Fin d) : (b i).val (x j • v j) = aug G (x j) * (b.repr (b i)) j := by
      rw [(b i).property, hv]
    simp only [term, Module.Basis.repr_self, Finsupp.single_apply] at eq
    simpa using eq

end SawinGS
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

abbrev basisElt (g : G) := MonoidAlgebra.of K G g

def extend (b : G → K) : RingOf G →ₗ[K] K :=
  (Finsupp.linearCombination K b).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extend_basis (b : G → K) (g : G) : extend b (basisElt g) = b g := by
  change Finsupp.linearCombination K b (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def twoCycles (G : Type) [Group G] : Submodule K (G × G → K) where
  carrier := {c | ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0}
  add_mem' := by
    intro c e hc he g h j
    simp only [Pi.add_apply]
    linear_combination hc g h j + he g h j
  zero_mem' := by intros g h j; simp
  smul_mem' := by
    intro a c hc g h j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hc g h j

def boundary (G : Type) [Group G] : (G → K) →ₗ[K] (G × G → K) where
  toFun b p := b p.2 - b (p.1*p.2) + b p.1
  map_add' := by intros; ext p; simp; ring
  map_smul' := by intros; ext p; simp; ring

def hTwo (G : Type) [Group G] : ℕ :=
  finrank K ((twoCycles G).map (LinearMap.range (boundary G)).mkQ)

variable {d : ℕ} (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
  (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)

include lift in
theorem rel_mem (g h : G) : basisElt g • t h - t (g*h) + t g ∈ f.ker := by
  rw [mem_ker,map_add,map_sub,map_smul,lift,lift,lift,smul_eq_mul]
  unfold basisElt
  rw [map_mul]
  noncomm_ring

def rel (lift : ∀ g, f (t g) = basisElt g - 1) (g h : G) : f.ker :=
  ⟨_,rel_mem f t lift g h⟩

def relCochain (lift : ∀ g, f (t g) = basisElt g - 1) :
    invariantDual G f.ker →ₗ[K] (G × G → K) where
  toFun φ p := φ.val (rel f t lift p.1 p.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include lift in
theorem rel_cocycle (φ : invariantDual G f.ker) : relCochain f t lift φ ∈ twoCycles G := by
  intro g h j
  have iden : basisElt g • rel f t lift h j - rel f t lift (g*h) j +
      rel f t lift g (h*j) - rel f t lift g h = 0 := by
    apply Subtype.ext
    change basisElt g • (basisElt h • t j - t (h*j) + t h) -
      (basisElt (g*h) • t j - t (g*h*j) + t (g*h)) +
      (basisElt g • t (h*j) - t (g*(h*j)) + t g) -
      (basisElt g • t h - t (g*h) + t g) = 0
    unfold basisElt
    rw [smul_add,smul_sub,map_mul,mul_smul,mul_assoc]
    abel
  have e := congrArg φ.val iden
  rw [map_sub,map_add,map_sub,φ.property,aug_of,one_mul,map_zero] at e
  exact e

theorem extension_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (z : Dual K (Fin d → RingOf G)) (inv : z ∈ invariantDual G (Fin d → RingOf G))
    (x : f.ker) : z x = 0 := by
  have decomp : (∑ i, x.val i • (Pi.single i (1:RingOf G) : Fin d → RingOf G)) = x.val := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inv, minimal _ x.property i, zero_mul]

end SawinGS

end
end

section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] {d : ℕ}
    (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
    (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)
    (zero : ∀ x, aug G (f x) = 0)

include lift zero in
theorem invariant_lift (z : Dual K (Fin d → RingOf G))
    (kerInv : ∀ (g : G) (x : f.ker), z (basisElt g • x.val) = z x.val)
    (basisInv : ∀ g h : G, z (basisElt g • t h) = z (t h)) :
    z ∈ invariantDual G (Fin d → RingOf G) := by
  apply (invariant_iff z).mpr
  intro g x
  have step (a : RingOf G) : ∃ y, z (basisElt g • y) = z y ∧
      f y = a - aug G a • (1:RingOf G) := by
    induction a using MonoidAlgebra.induction_on with
    | of h => exact ⟨t h, basisInv g h, by rw [aug_of,one_smul]; exact lift h⟩
    | add a b ha hb =>
      obtain ⟨u,hu,eu⟩ := ha
      obtain ⟨v,hv,ev⟩ := hb
      refine ⟨u+v,by rw [smul_add,map_add,hu,hv,map_add],?_⟩
      rw [map_add,eu,ev,map_add,add_smul]
      abel
    | smul c a ha =>
      obtain ⟨u,hu,eu⟩ := ha
      refine ⟨c • u,by rw [← smul_comm c,map_smul,hu,map_smul],?_⟩
      change (f.restrictScalars K) (c • u) = _
      rw [map_smul,show (f.restrictScalars K) u = _ from eu,map_smul,smul_sub,smul_smul,smul_eq_mul]
  obtain ⟨y,hy,fy⟩ := step (f x)
  rw [zero,zero_smul,sub_zero] at fy
  have h := kerInv g ⟨x-y,by rw [mem_ker,map_sub,fy,sub_self]⟩
  change z (basisElt g • (x-y)) = z (x-y) at h
  rw [smul_sub,map_sub,map_sub,hy] at h
  exact sub_left_inj.mp h

include lift zero in
theorem rel_boundary_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (φ : invariantDual G f.ker) (b : G → K)
    (cob : boundary G b = relCochain f t lift φ) : φ = 0 := by
  obtain ⟨ell,he⟩ := (Subspace.dualRestrict_surjective (W := f.ker.restrictScalars K)) φ.val
  have e (x : f.ker) : ell x.val = φ.val x := LinearMap.congr_fun he x
  let c : G → K := fun g => b g - ell (t g)
  let z := ell + (extend c).comp (f.restrictScalars K)
  have ez (x : f.ker) : z x.val = φ.val x := by
    change ell x.val + extend c (f x.val) = _
    rw [e,mem_ker.mp x.property,map_zero,add_zero]
  have delta (g h : G) :
      z (basisElt g • t h) - z (t (g*h)) + z (t g) = b h - b (g*h) + b g := by
    rw [← map_sub,← map_add]
    exact (ez (rel f t lift g h)).trans (congrFun cob (g,h)).symm
  have e1 : c 1 = 0 := by
    have heq : ell (t 1) = b 1 := by
      have w := (e (rel f t lift 1 1)).trans (congrFun cob (1,1)).symm
      change ell (basisElt (1:G) • t 1 - t (1*1) + t 1) = b 1 - b (1*1) + b 1 at w
      rw [show basisElt (1:G) = 1 from map_one _, one_smul, one_mul, sub_self, zero_add,
        sub_self,zero_add] at w
      exact w
    exact sub_eq_zero.mpr heq.symm
  have eval (g : G) : z (t g) = b g := by
    change ell (t g) + extend c (f (t g)) = _
    have one : extend c 1 = 0 := by
      rw [← show basisElt (1:G) = 1 from map_one _,extend_basis,e1]
    rw [lift,map_sub,extend_basis,one,sub_zero]
    exact add_sub_cancel _ _
  have inv : z ∈ invariantDual G (Fin d → RingOf G) := by
    apply invariant_lift f t lift zero
    · intro g x
      have h := ez (basisElt g • x)
      rw [φ.property,aug_of,one_mul] at h
      exact h.trans (ez x).symm
    · intro g h
      have eq := delta g h
      rw [eval,eval] at eq
      rw [eval]
      exact sub_left_inj.mp (add_right_cancel eq)
  apply Subtype.ext
  ext x
  exact (ez x).symm.trans (extension_zero f minimal z inv x)

include lift zero in
theorem relation_dim_le [Finite G] (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0) :
    finrank K (invariantDual G f.ker) ≤ hTwo G := by
  let q := (boundary G).range.mkQ
  let p := q.comp (relCochain f t lift)
  have hi : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro φ h
    have hz : q (relCochain f t lift φ) = 0 := h
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (boundary G).range).mp hz
    exact rel_boundary_zero f t lift zero minimal φ b hb
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨φ,rfl⟩
  exact ⟨_,rel_cocycle f t lift φ,rfl⟩

end SawinGS
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

def characters (G : Type) [Group G] : Submodule K (G → K) where
  carrier := {b | ∀ g h, b (g*h) = b g + b h}
  add_mem' := by
    intro b c hb hc x y
    simp only [Pi.add_apply,hb x y,hc x y]; ring
  zero_mem' := by intro x y; simp
  smul_mem' := by intro a b hb x y; simp only [Pi.smul_apply,hb x y,smul_add]

def hOne (G : Type) [Group G] := finrank K (characters G)

theorem derivation (b : characters G) (a x : RingOf G) :
    extend b.val (a*x) = aug G a * extend b.val x + extend b.val a * aug G x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      change extend b.val (basisElt g * basisElt h) = _
      rw [← map_mul, aug_of, aug_of, one_mul, mul_one]
      change extend b.val (basisElt (g*h)) = extend b.val (basisElt h) + extend b.val (basisElt g)
      rw [extend_basis,extend_basis,extend_basis,b.property,add_comm]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]; ring
    | smul c x hx => rw [mul_smul_comm,map_smul,hx,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add]; ring
  | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring

abbrev augIdeal (G : Type) [Group G] := RingHom.ker (aug G)

theorem chars_le [Finite G] :
    hOne G ≤ finrank K (invariantDual G (augIdeal G)) := by
  let I := augIdeal G
  let L (b : characters G) := (extend b.val).comp (I.restrictScalars K).subtype
  have inv (b : characters G) : L b ∈ invariantDual G I := by
    intro a x
    change extend b.val (a*x.val) = aug G a * extend b.val x.val
    rw [derivation,RingHom.mem_ker.mp x.property,mul_zero,add_zero]
  have eval (b : characters G) (g : G) :
      L b ⟨basisElt g - 1,by change basisElt g - 1 ∈ I; rw [RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]⟩ = b.val g := by
    have h : b.val 1 = 0 := by
      have e := b.property 1 1
      rw [one_mul] at e
      exact (add_left_cancel (show b.val 1 + b.val 1 = b.val 1 + 0 by rw [← e,add_zero]))
    change extend b.val (basisElt g - 1) = _
    rw [map_sub,extend_basis,← show basisElt (1:G) = 1 from map_one _,extend_basis,h,sub_zero]
  have eq (b c : characters G) (h : L b = L c) : b = c := by
    apply Subtype.ext
    funext g
    rw [← eval b g,h,eval]
  have add (b c : characters G) : extend (b+c).val = extend b.val + extend c.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  have smul (a : K) (b : characters G) : extend (a • b).val = a • extend b.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  let e : characters G →ₗ[K] invariantDual G I :=
    { toFun := fun b => ⟨L b,inv b⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        change (extend (b+c).val).comp _ = _
        rw [add]; rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        change (extend (a • b).val).comp _ = _
        rw [smul]; rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := e)
    (fun b c h => eq b c (congrArg Subtype.val h))

theorem finite_two_group [Finite G] (pg : IsPGroup 2 G) (hd : 2 ≤ hOne G) :
    (hOne G)^2 < 4*hTwo G := by
  let I := augIdeal G
  let d := finrank K (invariantDual G I)
  obtain ⟨F,sur,minF⟩ := free_cover I pg
  let f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G := I.subtype.comp F
  have range : f.range = I := by
    rw [show f = I.subtype.comp F from rfl, range_comp_of_range_eq_top _ (range_eq_top.mpr sur),
      Submodule.range_subtype]
  have minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
    intro x hx
    exact minF x (show F x = 0 from Subtype.ext (mem_ker.mp hx))
  have zero (x) : aug G (f x) = 0 := (F x).property
  have exists_t (g : G) : ∃ y, f y = basisElt g - 1 := by
    change basisElt g - 1 ∈ f.range
    rw [range,RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]
  choose t lift using exists_t
  letI : FiniteDimensional K f.ker := inferInstanceAs (FiniteDimensional K (f.ker.restrictScalars K))
  obtain ⟨B,surB,_⟩ := free_cover f.ker pg
  have ex : f.ker = (f.ker.subtype.comp B).range := by
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr surB),Submodule.range_subtype]
  have proper : (1:RingOf G) ∉ f.range := by rw [range,RingHom.mem_ker,map_one]; exact one_ne_zero
  have right (x y) : f x * y ∈ f.range := by rw [range,RingHom.mem_ker,map_mul,zero,zero_mul]
  have le : hOne G ≤ d := chars_le
  exact lt_of_le_of_lt (Nat.pow_le_pow_left le 2)
    ((algebra_relation_bound K (hd.trans le) f _ ex proper right
      (by rw [range]; exact minimal)).trans_le
      (Nat.mul_le_mul_left 4 (relation_dim_le f t lift zero minimal)))

end SawinGS

end
end

section
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [Algebra E M]
  (P : Ideal (𝓞 M)) [P.IsPrime] (σ : Gal(M/E))
  (inertia : ∀ u : 𝓞 M, ∃ z ∈ P, (z : M) = σ (u : M) - u)

include inertia in
theorem flip_mem {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x) :
    (2:𝓞 M) ∈ P ∨ (a:𝓞 M) ∈ P := by
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (a:ℤ) : ℤ[X]),monic_X_pow_sub_C _ (by decide),?_⟩
    simp [sq]
  obtain ⟨z,hz,eq⟩ := inertia ⟨x,hi⟩
  change (z:M) = σ x - x at eq
  have he : z^2 = (2:𝓞 M)^2 * a := by
    apply Subtype.ext
    change (z:M)^2 = (2:M)^2 * (a:M)
    rw [eq,neg,← sq]
    ring
  have hm := P.mul_mem_left z hz
  rw [← pow_two,he] at hm
  exact ((inferInstance : P.IsPrime).mem_or_mem hm).imp
    (fun h => (inferInstance : P.IsPrime).mem_of_pow_mem 2 h) id

include inertia in
theorem no_dyadic_flip {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x)
    (one : a % 4 = 1) (dyadic : (2:𝓞 M) ∈ P) : False := by
  let j := a / 4
  have ha : a = 4*j+1 := by unfold j; omega
  let y := (1+x)/2
  have hy : y^2 = y + j := by
    rw [ha] at sq
    push_cast at sq
    unfold y
    linear_combination sq / 4
  have hi : IsIntegral ℤ y := by
    refine ⟨(X^2 - (X+C (j:ℤ)) : ℤ[X]),monic_X_pow_sub (by rw [degree_X_add_C]; norm_num),?_⟩
    simp [hy]
  obtain ⟨z,hz,eq⟩ := inertia ⟨y,hi⟩
  change (z:M) = σ y - y at eq
  have ez : (z:M) = -x := by rw [eq]; unfold y; rw [map_div₀,map_add,map_one,neg,map_ofNat]; ring
  have rel : z*z - (2*j)*2 = (1:𝓞 M) := by
    apply Subtype.ext
    change (z:M)*(z:M) - (2*(j:M))*2 = 1
    rw [ez, neg_mul_neg, ← pow_two,sq,ha]
    push_cast
    ring
  apply (inferInstance : P.IsPrime).ne_top
  rw [Ideal.eq_top_iff_one, ← rel]
  exact P.sub_mem (P.mul_mem_left z hz) (P.mul_mem_left _ dyadic)

include inertia in
theorem fixed_of_product {x y : M} {a b : ℕ} (hx : x^2 = a) (hy : y^2 = b)
    (cop : a.Coprime b) (mod4 : (a*b) % 4 = 3) (fixed : σ (x*y) = x*y) : σ x = x := by
  have hs : (σ x)^2 = x^2 := by rw [← map_pow,hx,map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  by_cases nz : x = 0
  · simp [nz]
  have neg : σ y = -y := by
    rw [map_mul,h,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at fixed
    exact mul_left_cancel₀ nz fixed
  have two : (2:𝓞 M) ∈ P := by
    by_contra hn
    have ha := (flip_mem P σ inertia hx h).resolve_left hn
    have hb := (flip_mem P σ inertia hy neg).resolve_left hn
    have hc : IsCoprime (a:𝓞 M) (b:𝓞 M) := by
      simpa using cop.isCoprime.map (algebraMap ℤ (𝓞 M))
    obtain ⟨u,v,e⟩ := hc
    exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one P).mpr
      (e ▸ P.add_mem (P.mul_mem_left u ha) (P.mul_mem_left v hb)))
  have parity : a % 4 = 1 ∨ b % 4 = 1 := by
    rw [Nat.mul_mod] at mod4
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    have hb := Nat.mod_lt b (by decide : 0 < 4)
    generalize a % 4 = c at *
    generalize b % 4 = d at *
    interval_cases c <;> interval_cases d <;> omega
  rcases parity with pa | pb
  · exact (no_dyadic_flip P σ inertia hx h pa two).elim
  · exact (no_dyadic_flip P σ inertia hy neg pb two).elim

end SawinTower
end

section
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [NumberField E] [Algebra E M]

theorem trivial_inertia_unramified [IsGalois E M]
    (h : ∀ (P : Ideal (𝓞 M)) [P.IsMaximal] (σ : Gal(M/E)),
      (∀ u : 𝓞 M, ∃ z ∈ P, (z:M) = σ (u:M) - u) → σ = 1) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  by_contra bad
  obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal _ bad
  let : P.IsPrime := hP.isPrime
  let Q := P.under (𝓞 E)
  let : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) P
  let : Q.IsPrime := (inferInstance : Q.IsMaximal).isPrime
  let : P.LiesOver Q := ⟨rfl⟩
  let : Finite Q.ResidueField := Finite.of_surjective
    (algebraMap (𝓞 E ⧸ Q) Q.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective Q z
      exact ⟨algebraMap (𝓞 E) (𝓞 E ⧸ Q) x,
        (IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E ⧸ Q) _ x).symm⟩)
  apply (not_dvd_differentIdeal_iff (A := 𝓞 E) (P := P)).mpr _ (Ideal.dvd_iff_le.mpr hDP)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  let : MulSemiringAction Gal(M/E) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction (𝓞 E) E M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/E) (𝓞 E) (𝓞 M) E M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q P Gal(M/E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/E)) Q P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext (h P σ.val ?_)⟩
  intro u
  refine ⟨σ.val • u - u,σ.property u,?_⟩
  exact congrArg (fun v : M => v - u) (algebraMap_galRestrict_apply (𝓞 E) σ.val u)

theorem square_product {T : Finset ℕ} (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) :
    (∏ q ∈ T, r q)^2 = ((∏ q ∈ T, q : ℕ) : M) := by
  rw [← Finset.prod_pow, Nat.cast_prod]
  exact Finset.prod_congr rfl sq

theorem genus_unramified [IsGalois E M]
    (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q) (parity : (∏ q ∈ T, q) % 4 = 3)
    (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) (gen : Algebra.adjoin ℚ (r '' (T:Set ℕ)) = ⊤)
    (fixed : ∀ σ : Gal(M/E), σ (∏ q ∈ T, r q) = ∏ q ∈ T, r q) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ hσ
  apply AlgEquiv.restrictScalars_injective ℚ
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨q,hq,rfl⟩
  let U := T.erase q
  have cop : q.Coprime (∏ i ∈ U, i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact (pr q hq).coprime_iff_not_dvd.mpr fun dvd =>
      ne ((Nat.prime_dvd_prime_iff_eq (pr q hq) (pr i mem)).mp dvd).symm
  have hy : (∏ i ∈ U, r i)^2 = ((∏ i ∈ U, i : ℕ) : M) :=
    square_product r (fun i hi => sq i (Finset.mem_erase.mp hi).2)
  refine fixed_of_product P σ hσ (sq q hq) hy cop ?_ ?_
  · exact (congrArg (· % 4) (T.mul_prod_erase (fun i => i) hq)).trans parity
  · unfold U
    rw [T.mul_prod_erase r hq, fixed]

end SawinTower
end

section
namespace SawinGS
open Module NumberField
open scoped NumberField

theorem elementary_quotient {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (π : G →* H) (sur : Function.Surjective π) (exp : ∀ h : H, h^2 = 1) :
    Nat.card H ≤ 2^hOne G := by
  classical
  have inv (h : H) : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq, exp])
  letI : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun a b => by rw [← inv (a*b),mul_inv_rev,inv b,inv a] }
  letI : Module K (Additive H) :=
    AddCommGroup.zmodModule (n := 2) (fun h => by
      change Additive.ofMul (h.toMul^2) = Additive.ofMul 1
      rw [exp])
  let ψ : Dual K (Additive H) →ₗ[K] characters G :=
    { toFun := fun f => ⟨fun x => f (Additive.ofMul (π x)), by
        intro x y
        dsimp only
        rw [map_mul]
        exact map_add f (Additive.ofMul (π x)) (Additive.ofMul (π y))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective ψ := by
    intro f g eq
    apply LinearMap.ext
    intro h
    obtain ⟨x,hx⟩ := sur h.toMul
    have hfg := congrFun (congrArg Subtype.val eq) x
    change f (Additive.ofMul (π x)) = g (Additive.ofMul (π x)) at hfg
    rwa [hx] at hfg
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at rank
  have card : Nat.card H = 2^finrank K (Additive H) := by
    change Nat.card (Additive H) = _
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  rw [card]
  exact Nat.pow_le_pow_right (by decide) rank

theorem galois_rank {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) : t-1 ≤ hOne Gal(F/E) := by
  have card := elementary_quotient (AlgEquiv.restrictNormalHom M (F := E) (K₁ := F))
    (AlgEquiv.restrictNormalHom_surjective F) exp
  rw [IsGalois.card_aut_eq_finrank] at card
  have cmp : 2^t ≤ 2^(hOne Gal(F/E) + 1) := by
    rw [← size,← Module.finrank_mul_finrank ℚ E M,pow_succ']
    exact Nat.mul_le_mul base card
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

theorem excess_relations {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t s : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (pg : IsPGroup 2 Gal(F/E))
    (budget : 4*(t+s+1) ≤ (t-1)^2) :
    hOne Gal(F/E) + s + 2 < hTwo Gal(F/E) := by
  by_contra! h
  obtain ⟨hd,hr⟩ := rank_budget budget (galois_rank (F := F) base size exp) h
  exact (not_lt_of_ge hr) (finite_two_group pg hd)

end SawinGS
end

section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField IntermediateField

theorem genus_field {T : List ℕ} (nodup : T.Nodup) (pr : ∀ q ∈ T, Nat.Prime q)
    (parity : T.prod % 4 = 3)
    (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
    (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyReal E)
      (_ : Algebra E M) (_ : IsGalois E M),
      finrank ℚ E ≤ 2 ∧ (∃ y : E, y^2 = T.prod) ∧
      (∀ σ : Gal(M/E), σ^2 = 1) ∧ differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  let s : ℕ → M := fun q => if h : q ∈ T then r ⟨q,h⟩ else 0
  have hs : ∀ q ∈ T.toFinset, (s q)^2 = q := by
    intro q h
    have hm := List.mem_toFinset.mp h
    simpa only [s,dif_pos hm] using sq ⟨q,hm⟩
  have image : s '' (T.toFinset : Set ℕ) = Set.range r := by
    ext x
    constructor
    · rintro ⟨q,h,rfl⟩
      have hq := List.mem_toFinset.mp h
      exact ⟨⟨q,hq⟩,by simp [s,hq]⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,List.mem_toFinset.mpr q.property,by simp [s,q.property]⟩
  have prod : ∏ q ∈ T.toFinset, q = T.prod := by
    rw [List.prod_toFinset _ nodup]
    simp
  let z := ∏ q ∈ T.toFinset, s q
  have hz : z^2 = T.prod := by rw [← prod]; exact square_product s hs
  let E := ℚ⟮z⟯
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsTotallyReal E := IsTotallyReal.of_algebra E M
  have quad : ∀ x ∈ Set.range r, ∃ b : ℚ, x^2 = algebraMap ℚ M b := by
    rintro _ ⟨q,rfl⟩
    exact ⟨q.val,by simpa using sq q⟩
  letI : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators _ gen quad
  letI : IsGalois E M := IsGalois.tower_top_of_isGalois ℚ E M
  have deg : finrank ℚ E ≤ 2 := by
    let f : ℚ[X] := X^2-C (T.prod:ℚ)
    have van : aeval z f = 0 := by
      simp only [f,map_sub,map_pow,aeval_X,aeval_C,hz,map_natCast,sub_self]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank ℚ E = _ from IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z van) mon.ne_zero).trans
      (le_of_eq natDegree_X_pow_sub_C)
  let y : E := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    deg,⟨y,?_⟩,?_,?_⟩
  · apply (algebraMap E M).injective
    rw [map_pow,map_natCast]
    exact hz
  · intro σ
    apply AlgEquiv.restrictScalars_injective ℚ
    exact OMA.SawinLocal.exponent_two_of_quadratic_generators _ gen quad (σ.restrictScalars ℚ)
  · exact genus_unramified T.toFinset (fun q h => pr q (List.mem_toFinset.mp h))
      (prod.symm ▸ parity) s hs (by rw [image,gen]) (fun σ => σ.commutes y)

end SawinTower
end

section
/-! Transferring unramifiedness and complete splitting along a tower.
The first two lemmas are from @rautej1's R1.H2.R1.H1.R1. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

theorem inertia_ge_two_of_no_hom {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (h : ¬ Nonempty (𝓞 F →+* ZMod p))
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,hp.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  have pos := Ideal.inertiaDeg_pos P ℤ
  by_contra! hl
  have one : P.inertiaDeg ℤ = 1 := by omega
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P hp
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P,one,pow_one] at card
  let := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp (by rwa [← Nat.card_eq_fintype_card])
  exact h ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem odd_radical_inertia {F : Type*} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (h : ∀ a : ZMod p, a^2 ≠ (q : ZMod p))
    (t : F) (ht : t^2 = q) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : 2 ≤ P.inertiaDeg ℤ := by
  apply inertia_ge_two_of_no_hom hp _ P
  rintro ⟨g⟩
  have hi : IsIntegral ℤ t := by
    refine ⟨(X^2-C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [ht]
  let y : 𝓞 F := ⟨t,hi⟩
  have hy : y^2 = (q : 𝓞 F) := by ext; exact ht
  exact h (g y) (by simpa using congrArg g hy)

end OMA.SawinLocal

namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F]

theorem unramified_over_middle [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    (h : differentIdeal (𝓞 E) (𝓞 F) = ⊤) : differentIdeal (𝓞 M) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 M) (𝓞 F) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E M F (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 M) (𝓞 F)] at h
  exact top_unique (h.ge.trans Ideal.mul_le_left)

theorem lower_inertia {D p : ℕ} (hp : p.Prime)
    (ns : ∀ x : ℕ, x*x % p ≠ D % p)
    (y : M) (sq : y^2 = D)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine OMA.SawinLocal.odd_radical_inertia hp ?_ y sq P
  intro x h
  apply ns x.val
  simpa [pow_two,ZMod.val_mul,ZMod.val_natCast] using congrArg ZMod.val h

theorem local_index_one [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] : Q.ramificationIdx (𝓞 M) = 1 := by
  have un : Algebra.IsUnramifiedAt (𝓞 M) Q := by
    apply not_dvd_differentIdeal_iff.mp
    rw [Ideal.dvd_iff_le,h]
    exact fun le => (inferInstance : Q.IsPrime).ne_top (top_unique le)
  exact Ideal.ramificationIdx_eq_one _ _

theorem complete_splitting [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    {p : ℕ} (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (lo : 2 ≤ P.inertiaDeg ℤ)
    (hi : ∀ Q ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), Q.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 F)) = finrank M F := by
  classical
  let : Fintype (P.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have each (Q : P.primesOver (𝓞 F)) : Q.1.ramificationIdx (𝓞 M) * Q.1.inertiaDeg (𝓞 M) = 1 := by
    let : Q.val.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.trans Q.val P _
    have bound := hi Q.val ⟨inferInstance,inferInstance⟩
    rw [Ideal.inertiaDeg_tower (R := ℤ) P Q.val] at bound
    rw [local_index_one h Q.val,one_mul]
    have pos := Ideal.inertiaDeg_pos Q.val (𝓞 M)
    nlinarith
  have mass := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 F)
  rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
  simpa only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    using mass

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def FiniteStep : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ S : List ℕ, S.Nodup → (∀ p ∈ S, p.Prime ∧ p % 4 = 1) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) →
    hOne Gal(F/E) + S.length + 2 < hTwo Gal(F/E) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : IsGalois E L) (_ : F →ₐ[E] L),
      finrank ℚ F < finrank ℚ L ∧ IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 L), P.inertiaDeg ℤ ≤ 2

theorem unbounded (step : FiniteStep) {E M : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field M] [NumberField M] [IsTotallyReal M] [Algebra E M] [IsGalois E M]
    (base : finrank ℚ E ≤ 2) {t : ℕ} (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (unram : differentIdeal (𝓞 E) (𝓞 M) = ⊤)
    (S : List ℕ) (nodup : S.Nodup) (pr : ∀ p ∈ S, p.Prime ∧ p % 4 = 1)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2)
    (count : 4*(t+S.length+1) ≤ (t-1)^2) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : Algebra E F)
      (_ : IsGalois E F) (_ : M →ₐ[E] F), N ≤ finrank ℚ F ∧ IsPGroup 2 Gal(F/E) ∧
      differentIdeal (𝓞 E) (𝓞 F) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2 := by
  induction N with
  | zero =>
    exact ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      AlgHom.id E M,Nat.zero_le _,fun σ => ⟨1,by rw [pow_one,exp]⟩,unram,small⟩
  | succ N ih =>
    obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,localF⟩ := ih
    let : Algebra M F := ι.toRingHom.toAlgebra
    let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
    have excess := excess_relations base size exp pg count
    obtain ⟨L,fL,nL,rL,aL,gL,φ,big,pL,urL,localL⟩ :=
      step E F base pg ur S nodup pr inert localF excess
    exact ⟨L,fL,nL,rL,aL,gL,φ.comp ι,by omega,pL,urL,localL⟩

theorem of_finite_step (step : FiniteStep) :
    OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H1 := by
  intro T S tn sn tp parity pr count M _ _ _ r sq gen size N
  obtain ⟨E,fE,nE,rE,aE,gE,deg,⟨y,hy⟩,exp,unram⟩ :=
    genus_field tn (fun q h => (tp q h).1) parity M r sq gen
  have inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact lower_inertia (pr p hp).1 (pr p hp).2.2 y hy P
  have small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2 := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact OMA.SawinLocal.radical_generated_inertia r sq gen (pr p hp).1 P
  obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,loc⟩ :=
    unbounded step deg size exp unram S sn (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) inert small count N
  let : Algebra M F := ι.toRingHom.toAlgebra
  let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have diff := unramified_over_middle (M := M) ur
  refine ⟨F,fF,nF,rF,inferInstance,ge,diff,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  have hy' : (algebraMap E M y)^2 = (T.prod : M) := by rw [← map_pow,hy,map_natCast]
  exact complete_splitting diff P
    (lower_inertia (pr p hp).1 (pr p hp).2.2 _ hy' P) (loc p hp)

end SawinTower
end

section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem roots_bound (k : Type) [Field k] [Finite k] {n : ℕ} (hn : 1 < n)
    (fixed : ∀ x : k, x^n = x) : Nat.card k ≤ n := by
  classical
  let f : k[X] := X^n - X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  have all : ∀ x : k, x ∈ f.roots := fun x =>
    (Polynomial.mem_roots ne).mpr (by simp [Polynomial.IsRoot,f,fixed])
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (Finset.card_le_card (t := f.roots.toFinset) (fun x _ => Multiset.mem_toFinset.mpr (all x))).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg))

variable {E F L J : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field L] [NumberField L] [Field J] [NumberField J]

theorem residue_card {p : ℕ} (pr : p.Prime) (P : Ideal (𝓞 F)) [P.IsPrime] [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Nat.card (𝓞 F ⧸ P) = p ^ P.inertiaDeg ℤ := by
  have hp := Nat.prime_iff_prime_int.mp pr
  let : (Ideal.span {(p:ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simp [pr.ne_zero])
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  change Nat.card (𝓞 F ⧸ P) = p ^ (Ideal.span {(p:ℤ)}).inertiaDeg' P at card
  rwa [Ideal.inertiaDeg'_eq_inertiaDeg] at card

theorem frobenius_lift [Algebra F L] [IsGalois F L]
    {p : ℕ} (pr : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) :
    ∃ (σ : Gal(L/F)) (n : ℕ), 1 < n ∧ n ≤ p^2 ∧
      ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q := by
  classical
  let P := Q.under (𝓞 F)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 F) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let := Fintype.ofFinite (𝓞 L ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(L/F) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/F) (𝓞 F) (𝓞 L) F L
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ P) (𝓞 L ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(L/F) P Q frob
  refine ⟨τ.val,Fintype.card (𝓞 F ⧸ P), Fintype.one_lt_card, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card,residue_card pr]
    exact Nat.pow_le_pow_right pr.pos (hi P ⟨inferInstance,inferInstance⟩)
  intro x
  refine ⟨τ.val • x,algebraMap_galRestrict_apply (𝓞 F) τ.val x,Ideal.Quotient.eq.mp ?_⟩
  change Ideal.Quotient.mk Q (τ • x) = _
  rw [map_pow,← Ideal.Quotient.stabilizerHom_apply Q P Gal(L/F) τ x,hτ]
  exact FiniteField.frobeniusAlgEquivOfAlgebraic_apply _ _ _

theorem small_fixed_residue [Algebra J L] [Algebra F L] {p : ℕ} (pr : p.Prime)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (σ : Gal(L/F)) {n : ℕ} (pos : 1 < n) (bound : n ≤ p^2)
    (frob : ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q)
    (fixed : ∀ x : J, σ (algebraMap J L x) = algebraMap J L x) :
    (Q.under (𝓞 J)).inertiaDeg ℤ ≤ 2 := by
  classical
  let P := Q.under (𝓞 J)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 J) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Ideal.Quotient.field P
  apply (Nat.pow_le_pow_iff_right pr.one_lt).mp
  change p^P.inertiaDeg ℤ ≤ _
  rw [← residue_card pr]
  refine (roots_bound _ pos ?_).trans bound
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  symm
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver Q P,map_sub,map_pow]
  obtain ⟨u,hu,mem⟩ := frob (algebraMap (𝓞 J) (𝓞 L) y)
  have eq : u = algebraMap (𝓞 J) (𝓞 L) y := Subtype.ext (hu.trans (fixed y))
  rwa [eq] at mem

end SawinTower
end

section
namespace SawinTower
open NumberField Module
open scoped NumberField

section
variable {G : Type} [Group G] [Finite G]

theorem central_normal {H : Subgroup G} (hc : H ≤ Subgroup.center G) : H.Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (hc hn) g,mul_assoc,mul_inv_cancel,mul_one]
  exact hn

theorem card_join (H D : Subgroup G) [H.Normal] :
    Nat.card ↥(H ⊔ D) ≤ Nat.card H * Nat.card D := by
  let f : H × D → ↥(H ⊔ D) := fun x => ⟨x.1.val * x.2.val,
    Subgroup.mem_sup_of_normal_left.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩

theorem collect (K : Subgroup G) (R : ℕ → G → Prop) (S : List ℕ)
    (choice : ∀ p ∈ S, ∃ g ∈ K, g ∈ Subgroup.center G ∧ g^2 = 1 ∧ R p g) :
    ∃ H : Subgroup G, H ≤ K ∧ H ≤ Subgroup.center G ∧ Nat.card H ≤ 2^S.length ∧
      ∀ p ∈ S, ∃ g ∈ H, R p g := by
  induction S with
  | nil => exact ⟨⊥,bot_le,bot_le,by simp [Subgroup.card_bot],by simp⟩
  | cons p S ih =>
    obtain ⟨H,hk,hc,size,good⟩ := ih fun q h => choice q (List.mem_cons_of_mem _ h)
    obtain ⟨g,gk,gc,ge,r⟩ := choice p (by simp)
    let : H.Normal := central_normal hc
    refine ⟨H ⊔ Subgroup.zpowers g, sup_le hk (Subgroup.zpowers_le.mpr gk),
      sup_le hc (Subgroup.zpowers_le.mpr gc), ?_, ?_⟩
    · rw [List.length_cons,pow_succ]
      refine (card_join _ _).trans (Nat.mul_le_mul size ?_)
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ge)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨g,(show Subgroup.zpowers g ≤ H ⊔ Subgroup.zpowers g from le_sup_right)
        (Subgroup.mem_zpowers g),r⟩
    obtain ⟨a,ha,ra⟩ := good q hq
    exact ⟨a,(show H ≤ H ⊔ Subgroup.zpowers g from le_sup_left) ha,ra⟩
end

variable {E J : Type} [Field E] [NumberField E] [Field J] [NumberField J]

theorem unique_prime (base : finrank ℚ E ≤ 2) {p : ℕ} (pr : p.Prime)
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) :
    Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)) := by
  classical
  let I := Ideal.span {(p:ℤ)}
  have hp := Nat.prime_iff_prime_int.mp pr
  let : I.IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (by simp [pr.ne_zero])
  let : I.IsPrime := (inferInstance : I.IsMaximal).isPrime
  let : Fintype (I.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver I).fintype
  have mass := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 E)
  rw [IsFractionRing.finrank_eq ℤ ℚ (𝓞 E) E] at base
  have le : (∑ _ : I.primesOver (𝓞 E), (2:ℕ)) ≤ finrank ℤ (𝓞 E) := by
    rw [← mass]
    apply Finset.sum_le_sum
    intro P _
    exact (hi _ P.property).trans (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos P.val ℤ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at le
  apply Fintype.card_le_one_iff_subsingleton.mp
  exact (show Fintype.card (I.primesOver (𝓞 E)) ≤ 1 by omega)

theorem transfer_residue [Algebra E J] [IsGalois E J] {p : ℕ}
    (uniq : Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)))
    (Q P : Ideal (𝓞 J)) [Q.IsPrime] [P.IsPrime]
    [Q.LiesOver (Ideal.span {(p:ℤ)})] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Q.inertiaDeg ℤ = P.inertiaDeg ℤ := by
  let B := Q.under (𝓞 E)
  let C := P.under (𝓞 E)
  let : Q.LiesOver B := ⟨rfl⟩
  let : P.LiesOver C := ⟨rfl⟩
  have eq : B = C := congrArg Subtype.val (uniq.elim
    ⟨B,inferInstance,Ideal.LiesOver.tower_bot Q B _⟩
    ⟨C,inferInstance,Ideal.LiesOver.tower_bot P C _⟩)
  let : P.LiesOver B := eq.symm ▸ (inferInstance : P.LiesOver C)
  let : MulSemiringAction Gal(J/E) (𝓞 J) := IsIntegralClosure.MulSemiringAction (𝓞 E) E J (𝓞 J)
  let := IsGaloisGroup.of_isFractionRing Gal(J/E) (𝓞 E) (𝓞 J) E J
  rw [Ideal.inertiaDeg_tower (R := ℤ) B Q, Ideal.inertiaDeg_tower (R := ℤ) B P,
    ← Ideal.inertiaDegIn_eq_inertiaDeg B Q Gal(J/E), ← Ideal.inertiaDegIn_eq_inertiaDeg B P Gal(J/E)]

end SawinTower
end

section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_below (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 E) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  apply (Ideal.map_eq_top_iff (algebraMap (𝓞 F) (𝓞 L)) (FaithfulSMul.algebraMap_injective _ _)
    (Algebra.IsIntegral.isIntegral (R := 𝓞 F))).mp
  exact top_unique (h.ge.trans Ideal.mul_le_right)

omit [Algebra E F] [IsScalarTower E F L] in
theorem rank_compare (sm : finrank E L < finrank F L) : finrank ℚ F < finrank ℚ E := by
  by_contra! le
  have h := (Nat.mul_le_mul_right (finrank E L) le).trans_lt
    (Nat.mul_lt_mul_of_pos_left sm (finrank_pos (R := ℚ) (M := F)))
  rw [Module.finrank_mul_finrank,Module.finrank_mul_finrank] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 1600000 in
theorem sieve [IsGalois E L] [IsTotallyReal L] (base : finrank ℚ E ≤ 2)
    (S : List ℕ) (pr : ∀ p ∈ S, p.Prime)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2)
    (pg : IsPGroup 2 Gal(L/E)) (unram : differentIdeal (𝓞 E) (𝓞 L) = ⊤)
    (central : ∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E))
    (large : 2^S.length < finrank F L) :
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (_ : IsTotallyReal J)
      (_ : Algebra E J) (_ : IsGalois E J) (_ : F →ₐ[E] J),
      finrank ℚ F < finrank ℚ J ∧ IsPGroup 2 Gal(J/E) ∧ differentIdeal (𝓞 E) (𝓞 J) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 J), P.inertiaDeg ℤ ≤ 2 := by
  classical
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let ρ := AlgEquiv.restrictScalarsHom E (S:=F) (A:=L)
  let R : ℕ → Gal(L/E) → Prop := fun p g =>
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p:ℤ)}) ∧
      ∃ (σ : Gal(L/F)) (n : ℕ), ρ σ = g ∧ 1 < n ∧ n ≤ p^2 ∧
        ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q
  have choose : ∀ p ∈ S, ∃ g ∈ ρ.range, g ∈ Subgroup.center Gal(L/E) ∧ g^2 = 1 ∧ R p g := by
    intro p hp
    have pp := Nat.prime_iff_prime_int.mp (pr p hp)
    let : (Ideal.span {(p:ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime pp.ne_zero).mpr pp).isMaximal (by simp [(pr p hp).ne_zero])
    obtain ⟨Q,mQ,lQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) (Ideal.span {(p:ℤ)})
    obtain ⟨σ,n,pos,bnd,frob⟩ := frobenius_lift (pr p hp) Q (small p hp)
    exact ⟨ρ σ,⟨σ,rfl⟩,(central σ).2,by rw [← map_pow,(central σ).1,map_one],
      Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩
  obtain ⟨H,le,hc,size,places⟩ := collect ρ.range R S choose
  let J := IntermediateField.fixedField H
  let : H.Normal := central_normal hc
  let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
  let : NumberField J := NumberField.of_module_finite E J
  let : IsTotallyReal J := IsTotallyReal.of_algebra J L
  have fix (x : F) : algebraMap F L x ∈ J := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro g hg
    obtain ⟨σ,rfl⟩ := le hg
    exact σ.commutes x
  let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
  have cmp : finrank J L < finrank F L := by
    rw [show finrank J L = Nat.card H from IntermediateField.finrank_fixedField_eq_card H]
    exact size.trans_lt large
  refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,φ,
    rank_compare cmp,pg.of_surjective (AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L))
      (AlgEquiv.restrictNormalHom_surjective L),unramified_below (F:=J) unram,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  obtain ⟨g,hg,Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩ := places p hp
  let B := Q.under (𝓞 J)
  let : Q.LiesOver B := ⟨rfl⟩
  let : B.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q B _
  rw [transfer_residue (unique_prime base (pr p hp) (inert p hp)) P B]
  exact small_fixed_residue (J:=J) (pr p hp) Q σ pos bnd frob fun x =>
    (IntermediateField.mem_fixedField_iff H _).mp x.property _ hg

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def CentralLift : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E)) ∧
      2^(hTwo Gal(F/E)) ≤ 2^(hOne Gal(F/E)+2) * finrank F L

theorem step_of_central (supply : CentralLift) : FiniteStep := by
  intro E F _ _ _ _ _ _ _ _ base pg ur S _ pr inert small excess
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,central,size⟩ := supply E F base pg ur
  apply sieve base S (fun p hp => (pr p hp).1) inert small pL uL central
  by_contra! le
  have cmp := size.trans (Nat.mul_le_mul_left _ le)
  rw [← pow_add] at cmp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

theorem from_central (supply : CentralLift) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  SawinFinite.from_tower (of_finite_step (step_of_central supply))

end SawinTower
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J]

theorem boundary_ker (G : Type) [Group G] : (boundary G).ker = characters G := by
  ext b
  rw [mem_ker]
  change boundary G b = 0 ↔ ∀ g h, b (g*h) = b g + b h
  constructor
  · intro eq x y
    have h : b y - b (x*y) + b x = 0 := congrFun eq (x,y)
    linear_combination -h
  intro h
  ext ⟨x,y⟩
  change b y - b (x*y) + b x = 0
  rw [h]
  abel

theorem boundary_sub (G : Type) [Group G] : (boundary G).range ≤ twoCycles G := by
  rintro _ ⟨b,rfl⟩ x y z
  simp only [boundary,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  abel

theorem cochain_dim (G : Type) [Group G] [Finite G] :
    hTwo G + finrank K (G → K) = finrank K (twoCycles G) + hOne G := by
  have h := map_dim (boundary G).range.mkQ (twoCycles G)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (boundary_sub G)] at h
  have p := (boundary G).finrank_range_add_finrank_ker
  rw [boundary_ker] at p
  unfold hTwo hOne
  omega

variable (π : J →* G)

def pull : (G × G → K) →ₗ[K] (J × J → K) where
  toFun c q := c (π q.1,π q.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def inflated := (twoCycles G).map (pull π)
def inflationRank := finrank K ((inflated π).map (boundary J).range.mkQ)
def primitives := (inflated π).comap (boundary J)

theorem pull_injective (sur : Function.Surjective π) : Function.Injective (pull π) := by
  intro a b eq
  ext ⟨x,y⟩
  obtain ⟨u,rfl⟩ := sur x
  obtain ⟨v,rfl⟩ := sur y
  exact congrFun eq (u,v)

theorem inflation_dimension [Finite G] [Finite J] (sur : Function.Surjective π) :
    inflationRank π + finrank K (primitives π) = finrank K (twoCycles G) + hOne J := by
  have h := map_dim (pull π) (twoCycles G)
  rw [LinearMap.ker_eq_bot.mpr (pull_injective π sur),inf_eq_right.mpr bot_le,finrank_bot,add_zero] at h
  have i := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at i
  have l : (boundary J).ker ≤ primitives π := by
    intro x hx
    change boundary J x ∈ inflated π
    rw [mem_ker.mp hx]
    exact zero_mem _
  have j := map_dim (boundary J) (primitives π)
  rw [inf_eq_right.mpr l,boundary_ker] at j
  have e : (primitives π).map (boundary J) = inflated π ⊓ (boundary J).range := by
    rw [primitives,Submodule.map_comap_eq,inf_comm]
  rw [e] at j
  change finrank K (inflated π) = _ at h
  unfold hOne inflationRank
  omega

theorem prim_rule (b : primitives π) (x y : J) (hy : π y = 1) :
    b.val (x*y) = b.val x + (b.val y - b.val 1) ∧
    b.val (y*x) = b.val x + (b.val y - b.val 1) := by
  obtain ⟨c,_,eq⟩ := (show boundary J b.val ∈ inflated π from b.property)
  have h (u v : J) : c (π u,π v) = b.val v - b.val (u*v) + b.val u := congrFun eq (u,v)
  have a := h x y
  have d := h y x
  have i := h x 1
  have j := h 1 x
  rw [hy] at a d
  rw [map_one,mul_one] at i
  rw [map_one,one_mul] at j
  constructor
  · linear_combination a - i
  · linear_combination d - j

end SawinGS

end
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def evaluateN (n : π.ker) : Dual K (primitives π) where
  toFun b := b.val n.val - b.val 1
  map_add' := by
    intro b c
    change b.val _ + c.val _ - (b.val _ + c.val _) = _
    abel
  map_smul' := by
    intro a b
    exact (mul_sub a (b.val n.val) (b.val 1)).symm

theorem eval_mul (m n : π.ker) : evaluateN π (m*n) = evaluateN π m + evaluateN π n := by
  ext b
  change b.val (m.val*n.val) - b.val 1 = (b.val m.val - b.val 1) + (b.val n.val - b.val 1)
  rw [(prim_rule π b m.val n.val n.property).1]
  abel

theorem eval_identity : evaluateN π 1 = 0 := by
  ext b
  exact sub_self (b.val 1)

def evalSpace : Submodule K (Dual K (primitives π)) where
  carrier := Set.range (evaluateN π)
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,eval_mul π x y⟩
  zero_mem' := ⟨1,eval_identity π⟩
  smul_mem' := by
    rintro a _ ⟨n,rfl⟩
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl|rfl
    · rw [zero_smul]; exact ⟨1,eval_identity π⟩
    rw [one_smul]
    exact ⟨n,rfl⟩

def evaluateHom : π.ker →* Multiplicative (evalSpace π) where
  toFun n := Multiplicative.ofAdd ⟨evaluateN π n,⟨n,rfl⟩⟩
  map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (eval_identity π))
  map_mul' m n := congrArg Multiplicative.ofAdd (Subtype.ext (eval_mul π m n))

theorem eval_surj : Function.Surjective (evaluateHom π) := by
  intro x
  obtain ⟨n,hn⟩ := x.toAdd.property
  exact ⟨n,congrArg Multiplicative.ofAdd (Subtype.ext hn : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = x.toAdd)⟩

theorem annihilator_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    finrank K (evalSpace π).dualCoannihilator ≤ finrank K (G → K) := by
  classical
  let s := Function.surjInv sur
  have sec (x : G) : π (s x) = x := Function.surjInv_eq sur x
  let f : (evalSpace π).dualCoannihilator →ₗ[K] (G → K) :=
    { toFun := fun b x => b.val.val (s x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro b hb
  apply Subtype.ext
  apply Subtype.ext
  ext x
  let y := s (π x)
  let n : π.ker := ⟨y⁻¹*x, by rw [MonoidHom.mem_ker,map_mul,map_inv,show π y = π x from sec _,inv_mul_cancel]⟩
  have z : b.val.val n.val - b.val.val 1 = 0 :=
    (Submodule.mem_dualCoannihilator _).mp b.property _ (show evaluateN π n ∈ evalSpace π from ⟨n,rfl⟩)
  have hy : b.val.val y = 0 := congrFun (mem_ker.mp hb) (π x)
  have h := (prim_rule π b.val y n.val n.property).1
  rw [show y * n.val = x from mul_inv_cancel_left y x,hy,z,add_zero] at h
  exact h

theorem five_term_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    hTwo G + hOne J ≤ hOne G + inflationRank π + finrank K (evalSpace π) := by
  have h := cochain_dim G
  have e := inflation_dimension π sur
  have a := annihilator_bound π sur
  have f := Subspace.finrank_add_finrank_dualCoannihilator_eq (evalSpace π)
  omega

end SawinGS

end
end

section
noncomputable section
namespace SawinGS
open Module
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def cut : Subgroup J := (evaluateHom π).ker.map π.ker.subtype

theorem cut_le : cut π ≤ π.ker := by
  rintro x ⟨n,_,rfl⟩
  exact n.property

theorem cut_iff (n : π.ker) : n.val ∈ cut π ↔ evaluateN π n = 0 := by
  constructor
  · rintro ⟨m,hm,e⟩
    have eq : m = n := Subtype.ext e
    subst m
    exact congrArg (fun u : Multiplicative (evalSpace π) => u.toAdd.val)
      (MonoidHom.mem_ker.mp hm)
  intro h
  refine ⟨n,MonoidHom.mem_ker.mpr ?_,rfl⟩
  exact congrArg Multiplicative.ofAdd (Subtype.ext h : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = 0)

theorem cut_sq (x : J) (h : π x = 1) : x^2 ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  rw [sq]
  apply (cut_iff π (n*n)).mpr
  rw [eval_mul]
  ext b
  change evaluateN π n b + evaluateN π n b = 0
  rw [← two_mul,show (2:K) = 0 by decide,zero_mul]

theorem conj_eval (g : J) (n : π.ker) :
    ∃ m : π.ker, m.val = g*n.val*g⁻¹ ∧ evaluateN π m = evaluateN π n := by
  let m : π.ker := ⟨g*n.val*g⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,mul_one,mul_inv_cancel]⟩
  refine ⟨m,rfl,?_⟩
  ext b
  have l := (prim_rule π b g n.val n.property).1
  have r := (prim_rule π b g m.val m.property).2
  rw [show m.val*g = g*n.val from inv_mul_cancel_right _ _] at r
  exact add_left_cancel (r.symm.trans l)

theorem cut_normal : (cut π).Normal := by
  constructor
  intro x hx g
  let n : π.ker := ⟨x,cut_le π hx⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹ ∈ cut π
  rw [← he,cut_iff,ev,← cut_iff]
  exact hx

theorem cut_comm (g x : J) (h : π x = 1) : g*x*g⁻¹*x⁻¹ ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹*n.val⁻¹ ∈ cut π
  rw [← he]
  apply (cut_iff π (m*n⁻¹)).mpr
  rw [eval_mul,ev,← eval_mul,mul_inv_cancel,eval_identity]

theorem cut_card [Finite J] :
    Nat.card π.ker = 2^finrank K (evalSpace π) * Nat.card (cut π) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (G:=↥π.ker)
    (H:=Multiplicative (evalSpace π)) (evaluateHom π) (eval_surj π)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (evaluateHom π).ker,
    Nat.card_congr e.toEquiv,cut,Subgroup.card_map_of_injective π.ker.subtype_injective]
  change Nat.card (evalSpace π) * _ = _
  rw [Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card,ZMod.card]

theorem quotient_bound [Finite J] [Finite G] (sur : Function.Surjective π)
    (small : inflationRank π ≤ hOne J + 2) :
    2^hTwo G * Nat.card (cut π) ≤ 2^(hOne G + 2) * Nat.card π.ker := by
  have f := five_term_bound π sur
  rw [cut_card,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end SawinGS

end
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def InflationBound : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) ≤ hOne Gal(L/E) + 2

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem restriction_card :
    Nat.card (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)).ker = finrank F L := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let e := QuotientGroup.quotientKerEquivOfSurjective π (AlgEquiv.restrictNormalHom_surjective L)
  have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank E F L] at eq
  exact Nat.eq_of_mul_eq_mul_left finrank_pos eq.symm

theorem restrict_iff (σ : Gal(L/E)) :
    AlgEquiv.restrictNormalHom F σ = 1 ↔ ∀ x : F, σ (algebraMap F L x) = algebraMap F L x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ F x]
    change algebraMap F L ((AlgEquiv.restrictNormalHom F σ) x) = _
    rw [h]; rfl
  intro h
  ext x
  apply (algebraMap F L).injective
  exact (AlgEquiv.restrictNormal_commutes σ F x).trans (h x)

theorem central_of_cut {G A B : Type} [Group G] [Group A] [Group B]
    (π : A →* G) (ρ : A →* B) (sur : Function.Surjective ρ) (sub : cut π ≤ ρ.ker)
    (x : A) (hx : π x = 1) : (ρ x)^2 = 1 ∧ ρ x ∈ Subgroup.center B := by
  constructor
  · rw [← map_pow]
    exact sub (cut_sq π x hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g,rfl⟩ := sur y
  have eq : ρ (g*x*g⁻¹*x⁻¹) = 1 := sub (cut_comm π g x hx)
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [commutatorElement_def]
  simpa only [map_mul,map_inv] using eq

set_option maxHeartbeats 1800000 in
theorem central_of_inflation (supply : InflationBound) : CentralLift := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,small⟩ := supply E F base pg ur
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let H := cut π
  let : H.Normal := cut_normal π
  let J := IntermediateField.fixedField H
  let : NumberField J := NumberField.of_module_finite E J
  let : IsTotallyReal J := IsTotallyReal.of_algebra J L
  let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
  have fix (x : F) : algebraMap F L x ∈ J := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro σ hσ
    exact (restrict_iff (F:=F) σ).mp (cut_le π hσ) x
  let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
  let : Algebra F J := φ.toRingHom.toAlgebra
  let : IsScalarTower E F J := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let : IsScalarTower F J L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρ := AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L)
  have sur : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective L
  refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,pL.of_surjective ρ sur,unramified_below (F:=J) uL,?_,?_⟩
  · intro σ
    obtain ⟨x,hx⟩ := sur (σ.restrictScalars E)
    have hπ : π x = 1 := by
      apply (restrict_iff (F:=F) x).mpr
      intro y
      rw [IsScalarTower.algebraMap_apply F J L,← AlgEquiv.restrictNormal_commutes x J]
      change algebraMap J L (ρ x (algebraMap F J y)) = _
      rw [hx]
      exact congrArg (algebraMap J L) (σ.commutes y)
    have sub : H ≤ ρ.ker := by
      intro τ ht
      apply (restrict_iff (F:=J) τ).mpr
      exact fun y => (IntermediateField.mem_fixedField_iff H _).mp y.property τ ht
    have h := central_of_cut π ρ sur sub x hπ
    rw [hx] at h
    refine ⟨?_,h.2⟩
    apply AlgEquiv.restrictScalars_injective E
    exact (map_pow (AlgEquiv.restrictScalarsHom E (S:=F) (A:=J)) σ 2).trans h.1
  have h := quotient_bound π (AlgEquiv.restrictNormalHom_surjective L) small
  have rank : Nat.card (cut π) = finrank J L := (IntermediateField.finrank_fixedField_eq_card H).symm
  rw [rank,show Nat.card π.ker = finrank F L from restriction_card (E:=E),
    ← Module.finrank_mul_finrank F J L,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h finrank_pos

theorem from_inflation (h : InflationBound) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_central (central_of_inflation h)

end SawinTower
end

section
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U]
  (π : J →* G) (ρ : U →* J)

theorem inflated_cycles : inflated π ≤ twoCycles J := by
  rintro _ ⟨c,hc,rfl⟩ x y z
  simpa only [pull,coe_mk,AddHom.coe_mk,map_mul] using hc (π x) (π y) (π z)

theorem pull_boundary (c : J × J → K) (hc : c ∈ (boundary J).range) :
    pull ρ c ∈ (boundary U).range := by
  obtain ⟨b,rfl⟩ := hc
  refine ⟨b ∘ ρ,?_⟩
  ext ⟨x,y⟩
  change b (ρ y) - b (ρ (x*y)) + b (ρ x) = b (ρ y) - b (ρ x*ρ y) + b (ρ x)
  rw [map_mul]

theorem strict_drop [Finite J] [Finite U] (c : J × J → K)
    (hc : c ∈ inflated π) (ne : c ∉ (boundary J).range) (kill : pull ρ c ∈ (boundary U).range) :
    inflationRank (π.comp ρ) < inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have hlt : inflated π ⊓ (boundary J).range < inflated π ⊓ f.ker := by
    constructor
    · rintro x ⟨hx,bx⟩
      exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
    intro le
    exact ne (le (show c ∈ inflated π ⊓ f.ker from ⟨hc,(Submodule.Quotient.mk_eq_zero _).mpr kill⟩)).2
  have d := Submodule.finrank_lt_finrank_of_lt hlt
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) < _
  omega

end SawinGS

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def SingleLift : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range

theorem inflation_of_single (step : SingleLift) : InflationBound := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  let attainable : ℕ → Prop := fun n =>
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) = n
  classical
  have ex : ∃ n, attainable n := ⟨_,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,pg,ur,rfl⟩
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,rank⟩ := Nat.find_spec ex
  refine ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,?_⟩
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  by_contra! h
  obtain ⟨c,hc,ne,U,fU,nU,rU,aU,bU,tU,gU,pU,uU,kill⟩ :=
    step E L base pL uL (inflated π) (inflated_cycles π) h
  let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
  let : Algebra F U := ((algebraMap L U).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E F U := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply E L U, IsScalarTower.algebraMap_apply E F L]
    rfl
  have eq : AlgEquiv.restrictNormalHom F (F:=E) (K₁:=U) = π.comp ρ := by
    ext σ x
    apply (algebraMap F U).injective
    refine (AlgEquiv.restrictNormal_commutes σ F x).trans ?_
    rw [IsScalarTower.algebraMap_apply F L U,IsScalarTower.algebraMap_apply F L U]
    exact ((congrArg (algebraMap L U) (AlgEquiv.restrictNormal_commutes (ρ σ) F x)).trans
      (AlgEquiv.restrictNormal_commutes σ L (algebraMap F L x))).symm
  have m : attainable (inflationRank (π.comp ρ)) :=
    ⟨U,fU,nU,rU,aU,inferInstance,inferInstance,gU,pU,uU,by rw [eq]⟩
  exact (Nat.find_min ex ((strict_drop π ρ c hc ne kill).trans_eq rank)) m

end SawinTower
end

section
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def paritySign (F : Type) [Field F] (a : K) : F := if a = 0 then 1 else -1

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem sign_map {A B : Type} [Field A] [Field B] (f : A →+* B) (a : K) :
    f (paritySign A a) = paritySign B a := by
  unfold paritySign
  split <;> simp

theorem sign_equation (x y z t : K)
    (h : paritySign L z = paritySign L x * paritySign L y * paritySign L t) :
    y - z + x = t := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  have ne : (1:L) ≠ -1 := by
    intro he
    have : (2:L) = 0 := by linear_combination he
    exact two_ne_zero this
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    rcases cases2 z with rfl|rfl <;> rcases cases2 t with rfl|rfl <;>
    first | decide | simp [paritySign,ne,Ne.symm ne] at h

theorem sign_exists {a b : L} (h : a^2 = b^2) : ∃ t : K, a = paritySign L t * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨0,by simp [paritySign,h]⟩
  · exact ⟨1,by simp [paritySign,h]⟩

theorem kill_by_square_root (c : Gal(F/E) × Gal(F/E) → K) (b : Gal(F/E) → F)
    (y : F) (nz : y ≠ 0) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (cob : ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ))
    (z : L) (hz : z^2 = algebraMap F L y) :
    pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let B := fun σ : Gal(L/E) => algebraMap F L (b (π σ))
  have zne : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hz
    exact nz ((map_eq_zero_iff _ (algebraMap F L).injective).mp hz.symm)
  have eq (σ : Gal(L/E)) (x : F) : σ (algebraMap F L x) = algebraMap F L ((π σ) x) :=
    (AlgEquiv.restrictNormal_commutes σ F x).symm
  have ev (σ : Gal(L/E)) : ∃ a : K, σ z = paritySign L a * (B σ*z) := by
    apply sign_exists
    rw [← map_pow,hz,eq,sq,map_mul,map_pow,mul_pow,hz]
  choose a ha using ev
  refine ⟨a,?_⟩
  ext ⟨σ,τ⟩
  apply sign_equation (L:=L) (a σ) (a τ) (a (σ*τ)) (c (π σ,π τ))
  have nzB : B (σ*τ) * z ≠ 0 := by
    intro h
    have h' := ha (σ*τ)
    rw [h,mul_zero] at h'
    exact zne ((map_eq_zero_iff _ (σ*τ).injective).mp h')
  have hb : B σ * σ (B τ) = paritySign L (c (π σ,π τ)) * B (σ*τ) := by
    unfold B
    rw [eq,← map_mul,cob,map_mul,sign_map,map_mul π]
  apply mul_right_cancel₀ nzB
  rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,show σ (paritySign L (a τ)) = _ from
      sign_map σ.toRingEquiv.toRingHom (a τ),map_mul,ha σ]
  linear_combination paritySign L (a σ) * paritySign L (a τ) * z * hb

end SawinTower

end
end

section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def GoodRoot (y : F) : Prop :=
  (∀ φ : F →+* ℂ, 0 ≤ (φ y).re) ∧
  ∀ P : Ideal (𝓞 F), P.IsMaximal → ∃ (a b : 𝓞 F) (v : F),
    v^2*y = ((a^2 - 4*b : 𝓞 F) : F) ∧ a^2 - 4*b ∉ P

theorem root_real [IsTotallyReal F] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    IsTotallyReal L := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let f := φ.comp (algebraMap F L)
  have hf := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)
  have fixed (t : F) : starRingEnd ℂ (φ (algebraMap F L t)) = φ (algebraMap F L t) :=
    RingHom.congr_fun hf t
  have he : (φ z)^2 = f y := by rw [← map_pow,hz]; rfl
  have h0 : (f y).im = 0 := Complex.conj_eq_iff_im.mp (fixed y)
  have re := congrArg Complex.re he
  have im := (congrArg Complex.im he).trans h0
  simp only [sq,Complex.mul_re,Complex.mul_im] at re im
  have hz' : starRingEnd ℂ (φ z) = φ z := by
    apply Complex.conj_eq_iff_im.mpr
    rcases mul_eq_zero.mp (show (φ z).re * (φ z).im = 0 by linarith) with h|h
    · nlinarith [good.1 f]
    exact h
  refine RingHom.ext fun x => ?_
  change starRingEnd ℂ (φ x) = φ x
  have mem : x ∈ Algebra.adjoin F {z} := by rw [gen]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem t ht => rw [Set.mem_singleton_iff.mp ht]; exact hz'
  | algebraMap t => exact fixed t
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem integral_half (a b : 𝓞 F) (u : L)
    (hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)) :
    IsIntegral ℤ ((algebraMap F L (a:F) + u)/2) := by
  let t := (algebraMap F L (a:F) + u)/2
  have hi : IsIntegral (𝓞 F) t := by
    refine ⟨(X^2 - (C a*X - C b) : (𝓞 F)[X]),?_,?_⟩
    · apply monic_X_pow_sub
      apply lt_of_le_of_lt (degree_sub_le _ _)
      exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num))
    change aeval t (X^2 - (C a*X - C b) : (𝓞 F)[X]) = 0
    simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C]
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F L,IsScalarTower.algebraMap_apply (𝓞 F) F L]
    change u^2 = algebraMap F L ((a:F)^2 - 4*(b:F)) at hu
    rw [map_sub,map_mul,map_pow,map_ofNat] at hu
    change t^2 - (algebraMap F L (a:F)*t - algebraMap F L (b:F)) = 0
    unfold t
    linear_combination hu / 4
  exact isIntegral_trans t hi

theorem root_unramified [IsGalois F L] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ inertia
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  change σ z = z
  have s : (σ z)^2 = z^2 := by rw [← map_pow,hz,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h
  · exact h
  let Q := P.under (𝓞 F)
  let : P.LiesOver Q := ⟨rfl⟩
  obtain ⟨a,b,v,eq,unit⟩ := good.2 Q (Ideal.IsMaximal.under (𝓞 F) P)
  let u := algebraMap F L v * z
  have hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F) := by
    unfold u
    rw [mul_pow,hz,← map_pow,← map_mul,eq]
  obtain ⟨w,hw,ew⟩ := inertia ⟨_,integral_half a b u hu⟩
  have flip : σ u = -u := by unfold u; rw [map_mul,σ.commutes,h,mul_neg]
  have val : (w:L) = -u := by
    change (w:L) = σ ((algebraMap F L (a:F) + u)/2) - (algebraMap F L (a:F) + u)/2 at ew
    rw [ew,map_div₀,map_add,map_ofNat,σ.commutes,flip]
    ring
  have eqw : w^2 = algebraMap (𝓞 F) (𝓞 L) (a^2 - 4*b) := by
    apply Subtype.ext
    change (w:L)^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)
    rw [val,neg_sq,hu]
  apply False.elim
  apply unit
  rw [Ideal.mem_of_liesOver P Q,← eqw,sq]
  exact P.mul_mem_left _ hw

end SawinTower
end

section
namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem root_normal {A : Type} [Field A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Normal E A] (y : F) (b : Gal(F/E) → F) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (z : A) (hz : z^2 = algebraMap F A y) : Normal E F⟮z⟯ := by
  apply IntermediateField.restrictScalars_normal.mp
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  rintro _ ⟨x,hx,rfl⟩
  change σ x ∈ F⟮z⟯
  change x ∈ F⟮z⟯ at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    rw [Set.mem_singleton_iff.mp ht]
    let w := algebraMap F A (b (σ.restrictNormal F)) * z
    have e : (σ z)^2 = w^2 := by
      unfold w
      rw [← map_pow,hz,← AlgEquiv.restrictNormal_commutes σ F,sq,map_mul,map_pow,mul_pow,hz]
    have hw : w ∈ F⟮z⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self F z)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · rwa [h]
    rw [h]
    exact neg_mem hw
  | algebraMap t =>
    rw [← AlgEquiv.restrictNormal_commutes σ F]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx

theorem root_pgroup [IsGalois E L] (pg : IsPGroup 2 Gal(F/E))
    (deg : finrank F L ≤ 2) : IsPGroup 2 Gal(L/E) := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp pg
  rw [IsGalois.card_aut_eq_finrank] at hn
  apply IsPGroup.iff_card.mpr
  rw [IsGalois.card_aut_eq_finrank,← Module.finrank_mul_finrank E F L,hn]
  have hp : 0 < finrank F L := finrank_pos
  rcases (show finrank F L = 1 ∨ finrank F L = 2 by omega) with h|h
  · exact ⟨n,by rw [h,mul_one]⟩
  exact ⟨n+1,by rw [pow_succ,h]⟩

theorem root_different (e : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (f : differentIdeal (𝓞 F) (𝓞 L) = ⊤) : differentIdeal (𝓞 E) (𝓞 L) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L),e,f,Ideal.map_top,Ideal.top_mul]

def RootSupply : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (y : F) (b : Gal(F/E) → F), y ≠ 0 ∧ GoodRoot y ∧
      (∀ σ : Gal(F/E), σ y = (b σ)^2 * y) ∧
      ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ)

set_option maxHeartbeats 1500000 in
theorem single_of_root (supply : RootSupply) : SingleLift := by
  intro E F _ _ _ _ _ _ _ _ base pg ur V sub big
  obtain ⟨c,hc,ne,y,b,nz,good,sq,cob⟩ := supply E F base pg ur V sub big
  let A := AlgebraicClosure F
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A y) (by decide : 0 < 2)
  let L := F⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=F) z
  let : FiniteDimensional F L := (IntermediateField.adjoin.powerBasis hi).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : Normal E L := root_normal y b sq z hz
  let : IsGalois E L := IsGalois.mk
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let w := (IntermediateField.adjoin.powerBasis hi).gen
  have hw : w^2 = algebraMap F L y := by
    apply Subtype.ext
    exact hz
  have gen : Algebra.adjoin F {w} = ⊤ := (IntermediateField.adjoin.powerBasis hi).adjoin_gen_eq_top
  let : IsTotallyReal L := root_real good w hw gen
  have deg : finrank F L ≤ 2 := by
    let f : F[X] := X^2 - C y
    have van : aeval z f = 0 := by simp [f,hz]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank F L = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd F z van) mon.ne_zero).trans
      (le_of_eq natDegree_X_pow_sub_C)
  exact ⟨c,hc,ne,L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,root_pgroup pg deg,root_different ur (root_unramified good w hw gen),
    kill_by_square_root c b y nz sq cob w hw⟩

theorem from_root (supply : RootSupply) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_inflation (inflation_of_single (single_of_root supply))

end SawinTower
end

section
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U] (π : J →* G) (ρ : U →* J)

def pullChar : characters G →ₗ[K] characters J where
  toFun b := ⟨fun x => b.val (π x),fun g h => by dsimp only; rw [map_mul]; exact b.property _ _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pullChar_inj (sur : Function.Surjective π) : Function.Injective (pullChar π) := by
  intro b c h
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := sur x
  exact congrFun (congrArg Subtype.val h) y

theorem one_mono [Finite G] [Finite J] (sur : Function.Surjective π) :
    hOne G ≤ hOne J := finrank_le_finrank_of_injective (pullChar_inj π sur)

theorem inflation_mono [Finite J] [Finite U] : inflationRank (π.comp ρ) ≤ inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have le : inflated π ⊓ (boundary J).range ≤ inflated π ⊓ f.ker := by
    rintro x ⟨hx,bx⟩
    exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
  have d := Submodule.finrank_mono le
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) ≤ _
  omega
end SawinGS

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem new_character (x : E) (missing : ∀ t : F, t^2 ≠ algebraMap E F x)
    (z : L) (hz : z^2 = algebraMap F L (algebraMap E F x)) :
    hOne Gal(F/E) < hOne Gal(L/E) := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  have sur : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective L
  have nz : z ≠ 0 := by
    intro he
    apply missing 0
    apply (algebraMap F L).injective
    rw [map_pow,map_zero,← hz,he]
  rw [← IsScalarTower.algebraMap_apply] at hz
  have e (σ : Gal(L/E)) : ∃ t : K, σ z = paritySign L t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  have ch : a ∈ characters Gal(L/E) := by
    intro σ τ
    have eq : paritySign L (a (σ*τ)) = paritySign L (a σ) * paritySign L (a τ) * paritySign L 0 := by
      apply mul_right_cancel₀ nz
      rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
        show σ (paritySign L (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
        show paritySign L 0 = (1:L) by simp [paritySign]]
      ring
    have h := sign_equation _ _ _ _ eq
    linear_combination -h
  have proper : (LinearMap.range (pullChar π)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    obtain ⟨b,hb⟩ := (show (⟨a,ch⟩ : characters Gal(L/E)) ∈ LinearMap.range (pullChar π) by rw [top]; trivial)
    let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
    have hfix : ∀ τ : Gal(L/F), τ z = z := by
      intro τ
      have eπ : π (τ.restrictScalars E) = 1 := (restrict_iff (F:=F) _).mpr (fun y => τ.commutes y)
      have v : b.val (π (τ.restrictScalars E)) = a (τ.restrictScalars E) :=
        congrFun (congrArg Subtype.val hb) _
      have h0 := b.property 1 1
      rw [one_mul] at h0
      rw [eπ,show b.val 1 = 0 by linear_combination -h0] at v
      change (τ.restrictScalars E) z = z
      rw [ha,← v]; simp [paritySign]
    obtain ⟨t,ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) z).mpr hfix
    apply missing t
    apply (algebraMap F L).injective
    rw [map_pow,ht,hz,IsScalarTower.algebraMap_apply E F L]
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top, LinearMap.finrank_range_of_inj (pullChar_inj π sur)] at dim
  exact dim

end SawinTower

end
end

section
namespace SawinTower
open NumberField Module Polynomial SawinGS
open scoped NumberField IntermediateField

def OneImprovement : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (hOne Gal(F/E) < hOne Gal(L/E) ∨
      c ∉ (boundary Gal(F/E)).range ∧ pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range)

theorem inflation_of_improvement (step : OneImprovement) : InflationBound := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  let attainable : ℕ → Prop := fun n =>
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) - hOne Gal(L/E) = n
  classical
  have ex : ∃ n, attainable n := ⟨_,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,pg,ur,rfl⟩
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,rank⟩ := Nat.find_spec ex
  refine ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,?_⟩
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  by_contra! h
  obtain ⟨c,hc,U,fU,nU,rU,aU,bU,tU,gU,pU,uU,kill⟩ :=
    step E L base pL uL (inflated π) (inflated_cycles π) h
  let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
  let : Algebra F U := ((algebraMap L U).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E F U := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply E L U, IsScalarTower.algebraMap_apply E F L]
    rfl
  have eq : AlgEquiv.restrictNormalHom F (F:=E) (K₁:=U) = π.comp ρ := by
    ext σ x
    apply (algebraMap F U).injective
    refine (AlgEquiv.restrictNormal_commutes σ F x).trans ?_
    rw [IsScalarTower.algebraMap_apply F L U,IsScalarTower.algebraMap_apply F L U]
    exact ((congrArg (algebraMap L U) (AlgEquiv.restrictNormal_commutes (ρ σ) F x)).trans
      (AlgEquiv.restrictNormal_commutes σ L (algebraMap F L x))).symm
  have m : attainable (inflationRank (π.comp ρ) - hOne Gal(U/E)) :=
    ⟨U,fU,nU,rU,aU,inferInstance,inferInstance,gU,pU,uU,by rw [eq]⟩
  have d := Nat.find_min' ex m
  change inflationRank π - hOne Gal(L/E) = _ at rank
  change hOne Gal(L/E) + 2 < inflationRank π at h
  rcases kill with more|⟨ne,eq0⟩
  · have := inflation_mono π ρ
    omega
  have := strict_drop π ρ c hc ne eq0
  have := one_mono ρ (AlgEquiv.restrictNormalHom_surjective U)
  omega

def SaturatedRoots : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    (∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (y : F) (b : Gal(F/E) → F), y ≠ 0 ∧ GoodRoot y ∧
      (∀ σ : Gal(F/E), σ y = (b σ)^2 * y) ∧
      ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ)

set_option maxHeartbeats 1500000 in
theorem root_extension {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra E F] [IsGalois E F] (pg : IsPGroup 2 Gal(F/E))
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : F) (b : Gal(F/E) → F) (good : GoodRoot y) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧ ∃ w : L, w^2 = algebraMap F L y := by
  let A := AlgebraicClosure F
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A y) (by decide : 0 < 2)
  let L := F⟮z⟯
  have hi := Algebra.IsIntegral.isIntegral (R:=F) z
  let : FiniteDimensional F L := (IntermediateField.adjoin.powerBasis hi).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : Normal E L := root_normal y b sq z hz
  let : IsGalois E L := IsGalois.mk
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let w := (IntermediateField.adjoin.powerBasis hi).gen
  have hw : w^2 = algebraMap F L y := by
    apply Subtype.ext
    exact hz
  have gen : Algebra.adjoin F {w} = ⊤ := (IntermediateField.adjoin.powerBasis hi).adjoin_gen_eq_top
  let : IsTotallyReal L := root_real good w hw gen
  have deg : finrank F L ≤ 2 := by
    let f : F[X] := X^2 - C y
    have van : aeval z f = 0 := by simp [f,hz]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank F L = _ from IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd F z van) mon.ne_zero).trans
      (le_of_eq natDegree_X_pow_sub_C)
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,root_pgroup pg deg,root_different ur (root_unramified good w hw gen),
    w,hw⟩

theorem improve_of_saturated (supply : SaturatedRoots) : OneImprovement := by
  intro E F _ _ _ _ _ _ _ _ base pg ur V sub big
  by_cases full : ∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x
  · obtain ⟨c,hc,ne,y,b,nz,good,sq,cob⟩ := supply E F base pg ur full V sub big
    obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,w,hw⟩ := root_extension pg ur y b good sq
    exact ⟨c,hc,L,fL,nL,rL,aL,bL,tL,gL,pL,uL,Or.inr ⟨ne,kill_by_square_root c b y nz sq cob w hw⟩⟩
  push Not at full
  obtain ⟨x,good,missing⟩ := full
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,w,hw⟩ :=
    root_extension pg ur (algebraMap E F x) (fun _ => 1) good (by intro σ; simp [σ.commutes])
  exact ⟨0,V.zero_mem,L,fL,nL,rL,aL,bL,tL,gL,pL,uL,Or.inl (new_character x missing w hw)⟩

theorem from_saturated (supply : SaturatedRoots) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_inflation (inflation_of_improvement (improve_of_saturated supply))

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

/-- The required special case of injectivity of localization in the Brauer group.
A sign cocycle on an everywhere unramified extension of totally real fields
has a multiplicative primitive. This is an input, not an axiom. -/
def SignSplitting : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ c ∈ twoCycles Gal(F/E), ∃ b : Gal(F/E) → Fˣ,
      ∀ σ τ : Gal(F/E), (b σ : F) * σ (b τ : F) = paritySign F (c (σ,τ)) * (b (σ*τ) : F)

/-- Pigeonhole form of the arithmetic defect estimate. Only square classes,
the trace/discriminant condition, and real signs occur in this statement. -/
def DefectCount : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    (∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x) →
    ∀ (I : Type) [Finite I] (y : I → F), (∀ i, y i ≠ 0) →
    (∀ i (σ : Gal(F/E)), ∃ b : F, σ (y i) = b^2*y i) →
    2^(hOne Gal(F/E)+2) < Nat.card I →
    ∃ i j : I, i ≠ j ∧ ∃ a : E, a ≠ 0 ∧ GoodRoot (algebraMap E F a * (y i * y j))

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem sign_square (x : K) : (paritySign F x)^2 = 1 := by
  unfold paritySign
  split <;> simp

theorem sign_sub (x y : K) : paritySign F (x-y) = paritySign F x * paritySign F y := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    simp [paritySign,show (0:K)-1 ≠ 0 by decide]

theorem hilbert_square (c : Gal(F/E) × Gal(F/E) → K) (b : Gal(F/E) → Fˣ)
    (eq : ∀ σ τ : Gal(F/E), (b σ : F) * σ (b τ : F) = paritySign F (c (σ,τ)) * (b (σ*τ) : F)) :
    ∃ y : F, y ≠ 0 ∧ ∀ σ : Gal(F/E), σ y = (b σ : F)^2 * y := by
  let f := fun σ => b σ ^ 2
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply Units.ext
    change (↑(b (σ*τ)^2) : F) = σ (↑(b τ^2) : F) * (↑(b σ^2) : F)
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,
      mul_comm,← mul_pow,eq,mul_pow,sign_square,one_mul]
  obtain ⟨y,hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨y,y.ne_zero,fun σ => ?_⟩
  have he := congrArg Units.val (div_eq_iff_eq_mul.mp (hy σ))
  change σ (y:F) = (↑(b σ^2):F) * (y:F) at he
  simpa only [Units.val_pow_eq_pow_val] using he

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

set_option maxHeartbeats 1500000 in
theorem roots_of_arithmetic (split : SignSplitting) (count : DefectCount) : SaturatedRoots := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur full V sub large
  let Q := (boundary Gal(F/E)).range.mkQ
  let W := V.map Q
  have big : 2^(hOne Gal(F/E)+2) < Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) large
  let : Finite W := Nat.finite_of_card_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt big))
  have reps (i : W) : ∃ c ∈ V, Q c = i.val := i.property
  choose c mem hc using reps
  choose b hb using fun i => split E F base pg ur (c i) (sub (mem i))
  choose y nz sq using fun i => hilbert_square (c i) (b i) (hb i)
  obtain ⟨i,j,ne,a,na,good⟩ := count E F base pg ur full W y nz
    (fun i σ => ⟨_,sq i σ⟩) big
  refine ⟨c i - c j,V.sub_mem (mem i) (mem j),?_,_,
    fun σ => (b i σ : F) * (b j σ : F),?_,good,?_,?_⟩
  · intro h
    apply ne
    apply Subtype.ext
    rw [← hc,← hc,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  · exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap E F).injective).mpr na)
      (mul_ne_zero (nz i) (nz j))
  · intro σ
    rw [map_mul,σ.commutes,map_mul,sq,sq]
    ring
  intro σ τ
  rw [map_mul,Pi.sub_apply,sign_sub]
  change (b i σ : F) * (b j σ : F) * (σ (b i τ : F) * σ (b j τ : F)) = _
  rw [mul_mul_mul_comm,hb,hb,mul_mul_mul_comm]

theorem from_arithmetic (split : SignSplitting) (count : DefectCount) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_saturated (roots_of_arithmetic split count)

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [IsGalois E F]

theorem good_remove_square [IsTotallyReal F] {y z : F} (nz : z ≠ 0) (h : GoodRoot (y*z^2)) : GoodRoot y := by
  constructor
  · intro f
    have real (x : F) (hr : IsTotallyReal F) : (f x).im = 0 :=
      Complex.conj_eq_iff_im.mp (RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)) x)
    have h0 := h.1 f
    rw [map_mul,map_pow,sq,Complex.mul_re,Complex.mul_re,Complex.mul_im] at h0
    have im := real z inferInstance
    have re : (f z).re ≠ 0 := by
      intro he
      apply nz
      apply f.injective
      rw [map_zero]
      exact Complex.ext he im
    simp only [im,mul_zero,zero_mul,add_zero,sub_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 (mul_self_pos.mpr re)
  intro P m
  obtain ⟨a,b,v,hv,good⟩ := h.2 P m
  exact ⟨a,b,v*z,by rw [← hv]; ring,good⟩

theorem root_char (x : E) (z : F) (nz : z ≠ 0) (hz : z^2 = algebraMap E F x) :
    ∃ χ : characters Gal(F/E), ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z := by
  have e (σ : Gal(F/E)) : ∃ t : K, σ z = paritySign F t * z := by
    apply sign_exists
    rw [← map_pow,hz,σ.commutes]
  choose a ha using e
  refine ⟨⟨a,?_⟩,ha⟩
  intro σ τ
  have eq : paritySign F (a (σ*τ)) = paritySign F (a σ) * paritySign F (a τ) * paritySign F 0 := by
    apply mul_right_cancel₀ nz
    rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,
      show σ (paritySign F (a τ)) = _ from sign_map σ.toRingEquiv.toRingHom (a τ),ha σ,
      show paritySign F 0 = (1:F) by simp [paritySign]]
    ring
  have h := sign_equation _ _ _ _ eq
  linear_combination -h

theorem same_char {x y t : E} (nt : t ≠ 0) {z w : F}
    (hz : z^2 = algebraMap E F (x*t)) (hw : w^2 = algebraMap E F (y*t))
    (χ : characters Gal(F/E)) (az : ∀ σ : Gal(F/E), σ z = paritySign F (χ.val σ) * z)
    (aw : ∀ σ : Gal(F/E), σ w = paritySign F (χ.val σ) * w) :
    ∃ u : E, u^2 = x*y := by
  have fixed : ∀ σ : Gal(F/E), σ (z*w) = z*w := by
    intro σ
    rw [map_mul,az,aw,mul_mul_mul_comm,← sq,sign_square,one_mul]
  obtain ⟨v,hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) _).mpr fixed
  have h : v^2 = x*y*t^2 := by
    apply (algebraMap E F).injective
    rw [map_pow,hv,mul_pow,hz,hw,← map_mul]
    congr 1
    ring
  exact ⟨v/t, by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ nt)]⟩

theorem char_card (G : Type) [Group G] [Finite G] : Nat.card (characters G) = 2^hOne G := by
  rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,ZMod.card]
  rfl

end SawinTower
end

section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] [IsGalois E F] [IsTotallyReal F]

theorem twist_bound {I T D : Type} [Finite I] [Finite T] [Finite D]
    (y : I → F) (ny : ∀ i, y i ≠ 0)
    (full : ∀ x : E, GoodRoot (algebraMap E F x) → ∃ t : F, t^2 = algebraMap E F x)
    (bad : ∀ i j : I, i ≠ j → ∀ a : E, a ≠ 0 → ¬ GoodRoot (algebraMap E F a * (y i * y j)))
    (a : I × T → E) (nz : ∀ x, a x ≠ 0)
    (sep : ∀ i t s, (∃ u : E, u^2 = a (i,t)*a (i,s)) → t = s)
    (code : I × T → D)
    (good : ∀ x z, code x = code z →
      GoodRoot (algebraMap E F (a x*a z) * (y x.1 * y z.1))) :
    Nat.card I * Nat.card T ≤ Nat.card D * 2^hOne Gal(F/E) := by
  classical
  have same (x z : I × T) (h : code x = code z) : x.1 = z.1 := by
    by_contra ne
    exact bad _ _ ne _ (mul_ne_zero (nz x) (nz z)) (good x z h)
  have ref (d : Set.range code) : ∃ x, code x = d.val := d.property
  choose r hr using ref
  let s := fun x => r ⟨code x,x,rfl⟩
  have eq (x : I × T) : code x = code (s x) := (hr ⟨code x,x,rfl⟩).symm
  have root (x : I × T) : ∃ z : F, z^2 = algebraMap E F (a x * a (s x)) := by
    apply full
    apply good_remove_square (ny x.1)
    have h := good x (s x) (eq x)
    rwa [← same x _ (eq x),← sq] at h
  choose z hz using root
  have nn (x : I × T) : z x ≠ 0 := by
    intro e
    have h := hz x
    rw [e,zero_pow (by decide)] at h
    exact (mul_ne_zero (nz x) (nz (s x))) ((map_eq_zero_iff _ (algebraMap E F).injective).mp h.symm)
  choose χ hχ using fun x => root_char _ _ (nn x) (hz x)
  let f : I × T → D × characters Gal(F/E) := fun x => (code x,χ x)
  have inj : Function.Injective f := by
    rintro ⟨i,t⟩ ⟨j,u⟩ e
    have c : code (i,t) = code (j,u) := congrArg Prod.fst e
    have h : i = j := same _ _ c
    subst j
    have d : χ (i,t) = χ (i,u) := congrArg Prod.snd e
    have rfls : s (i,t) = s (i,u) := congrArg r (Subtype.ext c : (⟨code (i,t),(i,t),rfl⟩ : Set.range code) =
      ⟨code (i,u),(i,u),rfl⟩)
    have ht := hz (i,t)
    rw [rfls] at ht
    have ch := hχ (i,t)
    rw [d] at ch
    exact Prod.ext rfl (sep i t u (same_char (nz _) ht (hz (i,u)) _ ch (hχ (i,u))))
  simpa only [Nat.card_prod,char_card] using Nat.card_le_card_of_injective f inj

end SawinTower
end

section
noncomputable section
namespace SawinTower
open NumberField Module NumberField.Units NumberField.InfinitePlace
open scoped NumberField
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem real_place_card : Fintype.card (InfinitePlace E) = finrank ℚ E := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,← card_add_two_mul_card_eq_rank,
    IsTotallyReal.nrComplexPlaces_eq_zero]

abbrev UnitIndex := Bool × (Fin (NumberField.Units.rank E) → Bool)

theorem unit_index_size : Nat.card (UnitIndex E) = 2^finrank ℚ E := by
  have h : NumberField.Units.rank E + 1 = finrank ℚ E := by
    unfold NumberField.Units.rank
    rw [real_place_card]
    exact Nat.sub_add_cancel finrank_pos
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← pow_succ',h]

def signUnit (s : Bool) : (𝓞 E)ˣ := if s then -1 else 1

theorem sign_torsion (s : Bool) : signUnit E s ∈ torsion E := by
  cases s
  · exact (torsion E).one_mem
  change (-1 : (𝓞 E)ˣ) ∈ torsion E
  rw [torsion,CommGroup.mem_torsion,isOfFinOrder_iff_pow_eq_one]
  exact ⟨2,by decide,by simp⟩

def unitRep (x : UnitIndex E) : (𝓞 E)ˣ :=
  signUnit E x.1 * ∏ j, (fundSystem E j) ^ (x.2 j).toInt

theorem unitRep_distinct (x y : UnitIndex E) (u : (𝓞 E)ˣ)
    (eq : u^2 = unitRep E x * unitRep E y) : x = y := by
  obtain ⟨⟨ζ,f⟩,hu,_⟩ := exist_unique_eq_mul_prod E u
  let p : Fin (NumberField.Units.rank E) → ℤ := fun j => (x.2 j).toInt + (y.2 j).toInt
  have e₁ : u^2 = (signUnit E x.1 * signUnit E y.1) * ∏ j, (fundSystem E j) ^ (p j) := by
    rw [eq,unitRep,unitRep,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    simp only [p,zpow_add]
  have e₂ : u^2 = ζ.val^2 * ∏ j, (fundSystem E j) ^ (f j + f j) := by
    rw [hu,mul_pow,sq (∏ _, _),← Finset.prod_mul_distrib]
    simp only [zpow_add]
  have ex := (fun_eq_repr E ((torsion E).mul_mem (sign_torsion E x.1) (sign_torsion E y.1)) e₁).trans
    (fun_eq_repr E ((torsion E).pow_mem ζ.property 2) e₂).symm
  have ef : x.2 = y.2 := by
    funext j
    have he : (x.2 j).toInt + (y.2 j).toInt = f j + f j := congrFun ex j
    cases hx : x.2 j <;> cases hy : y.2 j <;> simp [hx,hy] at he ⊢ <;> omega
  refine Prod.ext ?_ ef
  have es : signUnit E x.1 * signUnit E y.1 = ζ.val^2 := by
    rw [ex] at e₁
    exact mul_right_cancel (e₁.symm.trans e₂)
  have ne : ζ.val^2 ≠ -1 := by
    intro h
    let g := embedding_of_isReal (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace E)))
    have h' : ((ζ.val : E)^2) = (-1:E) := by
      rw [← NumberField.Units.coe_pow,h]; rfl
    have q := congrArg g h'
    rw [map_pow,map_neg,map_one] at q
    nlinarith [sq_nonneg (g (ζ.val:E))]
  cases hx : x.1 <;> cases hy : y.1 <;> simp [signUnit,hx,hy] at es ⊢ <;> exact (ne es.symm).elim

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {E : Type} [Field E] [NumberField E]

theorem ideal_square_inj {I J : Ideal (𝓞 E)} (eq : I^2 = J^2) : I = J := by
  classical
  by_cases hi : I = 0
  · rw [hi,zero_pow (by decide)] at eq
    exact hi.trans (eq_zero_of_pow_eq_zero eq.symm).symm
  have hj : J ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at eq
    exact hi (eq_zero_of_pow_eq_zero eq)
  have e := congrArg normalizedFactors eq
  rw [normalizedFactors_pow,normalizedFactors_pow] at e
  have f : normalizedFactors I = normalizedFactors J := by
    ext p
    have d := congrArg (Multiset.count p) e
    simp only [Multiset.count_nsmul] at d
    omega
  exact (prod_normalizedFactors_eq_self hi).symm.trans
    ((congrArg Multiset.prod f).trans (prod_normalizedFactors_eq_self hj))

theorem principal_rep (I : (Ideal (𝓞 E))⁰) (h : ClassGroup.mk0 I = 1) :
    ∃ a : 𝓞 E, a ≠ 0 ∧ Ideal.span {a} = I.val := by
  let : I.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff I.property).mp h
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I.val
  refine ⟨a,?_,ha.symm⟩
  intro e
  exact nonZeroDivisors.ne_zero I.property (ha.trans (Ideal.span_singleton_eq_bot.mpr e))

def ClTwo (E : Type) [Field E] [NumberField E] :=
  (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).ker

theorem square_ideal_generators (E : Type) [Field E] [NumberField E] :
    ∃ (I : ClTwo E → (Ideal (𝓞 E))⁰) (a : ClTwo E → 𝓞 E),
    ∀ c, ClassGroup.mk0 (I c) = c.val ∧ a c ≠ 0 ∧ Ideal.span {a c} = (I c).val^2 := by
  choose I hI using fun c : ClTwo E => ClassGroup.mk0_surjective c.val
  have h (c : ClTwo E) : ClassGroup.mk0 ((I c)^2) = 1 := by rw [map_pow,hI]; exact c.property
  choose a na ea using fun c => principal_rep _ (h c)
  exact ⟨I,a,fun c => ⟨hI c,na c,ea c⟩⟩

theorem int_of_square {x : E} (u : 𝓞 E) (h : x^2 = (u:E)) :
    ∃ z : 𝓞 E, z^2 = u := by
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (n:=2) (by decide) (by rw [h]; exact u.property)
  exact ⟨⟨x,hi⟩,Subtype.ext h⟩

theorem unit_of_square {x : E} (u : (𝓞 E)ˣ) (h : x^2 = (u:E)) :
    ∃ z : (𝓞 E)ˣ, z^2 = u := by
  obtain ⟨z,hz⟩ := int_of_square u.val h
  have unit : IsUnit z := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hz.symm ▸ u.isUnit)
  exact ⟨unit.unit,Units.ext hz⟩

theorem equal_class {I J : (Ideal (𝓞 E))⁰} {a b : 𝓞 E}
    (ha : Ideal.span {a} = I.val^2) (hb : Ideal.span {b} = J.val^2)
    (u v : (𝓞 E)ˣ) (z : E) (h : z^2 = ((a * u.val * (b * v.val) : 𝓞 E) : E)) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = 1 := by
  obtain ⟨t,ht⟩ := int_of_square _ h
  have eq : Ideal.span {t} = (I * J).val := by
    apply ideal_square_inj
    change Ideal.span {t} ^ 2 = (I.val * J.val)^2
    rw [Ideal.span_singleton_pow,ht,← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.span_singleton_eq_top.mpr v.isUnit,
      Ideal.mul_top,Ideal.mul_top,ha,hb,mul_pow]
  rw [← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (I*J).property).mpr ⟨⟨t,eq.symm⟩⟩

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

abbrev TwistIndex := ↥(ClTwo E) × UnitIndex E

theorem twist_index_size :
    Nat.card (TwistIndex E) = Nat.card (ClTwo E) * 2^finrank ℚ E := by
  rw [Nat.card_prod,unit_index_size]

theorem twist_family :
    ∃ a : TwistIndex E → 𝓞 E,
      (∀ t, a t ≠ 0) ∧ (∀ t, ∃ I : Ideal (𝓞 E), Ideal.span {a t} = I^2) ∧
      ∀ t s, (∃ z : E, z^2 = (a t:E) * (a s:E)) → t = s := by
  obtain ⟨I,b,h⟩ := square_ideal_generators E
  let a (t : TwistIndex E) := b t.1 * (unitRep E t.2).val
  refine ⟨a,fun t => mul_ne_zero (h t.1).2.1 (unitRep E t.2).ne_zero,?_,?_⟩
  · intro t
    refine ⟨(I t.1).val,?_⟩
    unfold a
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (unitRep E t.2).isUnit,Ideal.mul_top,(h t.1).2.2]
  rintro ⟨c,x⟩ ⟨d,y⟩ ⟨z,hz⟩
  have e := equal_class (h c).2.2 (h d).2.2 (unitRep E x) (unitRep E y) z hz
  rw [(h c).1,(h d).1] at e
  have cd : c = d := by
    apply Subtype.ext
    apply mul_left_cancel (a := c.val)
    rw [e,← sq]
    exact c.property
  subst d
  have ne : (b c : E) ≠ 0 := fun he => (h c).2.1 (Subtype.ext he)
  have unit : (z/(b c:E))^2 = ((unitRep E x * unitRep E y : (𝓞 E)ˣ) : E) := by
    rw [div_pow,hz]
    change ((b c:E) * (unitRep E x:E) * ((b c:E) * (unitRep E y:E))) / (b c:E)^2 =
      (unitRep E x:E) * (unitRep E y:E)
    field_simp
  obtain ⟨u,hu⟩ := unit_of_square _ unit
  exact Prod.ext rfl (unitRep_distinct E x y u hu)

theorem class_cancel :
    Nat.card (ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range) =
      Nat.card (ClTwo E) := by
  let f := (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,mul_comm] at h
  have e := Subgroup.card_eq_card_quotient_mul_card_subgroup f.range
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (e.symm.trans h)

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

open Classical in
def ordI (P I : Ideal (𝓞 F)) := (normalizedFactors I).count P

theorem ordI_mul (P : Ideal (𝓞 F)) {I J : Ideal (𝓞 F)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ordI P (I*J) = ordI P I + ordI P J := by
  unfold ordI
  rw [normalizedFactors_mul hi hj,Multiset.count_add]

theorem ordI_sq (P I : Ideal (𝓞 F)) : ordI P (I^2) = 2 * ordI P I := by
  unfold ordI
  rw [normalizedFactors_pow,Multiset.count_nsmul]

theorem ordI_mult {P I : Ideal (𝓞 F)} (pr : Prime P) (ne : I ≠ 0) :
    ordI P I = multiplicity P I := by
  classical
  rw [multiplicity_eq_count_normalizedFactors pr.irreducible ne,normalize_eq]
  rfl

open Classical in
theorem ordI_map_prime (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) {p : Ideal (𝓞 E)} (hp : Prime p) :
    ordI P (p.map (algebraMap (𝓞 E) (𝓞 F))) = if P.under (𝓞 E) = p then 1 else 0 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  split
  · next he =>
    let : P.LiesOver p := ⟨he.symm⟩
    exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P
      (Ideal.map_ne_bot_of_ne_bot hp.ne_zero)).symm.trans (local_index_one ur P)
  · next he =>
    apply Multiset.count_eq_zero.mpr
    intro h
    have le := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors h))
    exact he (((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le
      (inferInstance : (P.under (𝓞 E)).IsPrime).ne_top le).symm

open Classical in
theorem ordI_map_prod (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {P : Ideal (𝓞 F)} (pr : Prime P) (S : Finset (Ideal (𝓞 E))) (hp : ∀ p ∈ S, Prime p) :
    ordI P ((∏ p ∈ S, p).map (algebraMap (𝓞 E) (𝓞 F))) =
      if P.under (𝓞 E) ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top]; simp only [ordI, normalizedFactors_one, Multiset.count_zero, Finset.notMem_empty, if_false]
  | @insert p S hn ih =>
    have h := hp p (Finset.mem_insert_self _ _)
    have ps : ∀ q ∈ S, Prime q := fun q hq => hp _ (Finset.mem_insert_of_mem hq)
    have ns : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (ps q hq).ne_zero
    rw [Finset.prod_insert hn,Ideal.map_mul,ordI_mul _ (Ideal.map_ne_bot_of_ne_bot h.ne_zero)
      (Ideal.map_ne_bot_of_ne_bot ns),ordI_map_prime ur pr h,ih ps]
    by_cases he : P.under (𝓞 E) = p
    · simp [he,hn]
    simp [he]

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem span_nz {a : 𝓞 F} (h : a ≠ 0) : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) :=
  mt Ideal.span_singleton_eq_bot.mp h

def InvSq (E : Type) [Field E] [Algebra E F] (x : F) :=
  ∀ σ : Gal(F/E), ∃ b : F, σ x = b^2*x

theorem ordI_conj [IsGalois E F] {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F))
    {P Q : Ideal (𝓞 F)} (pr : Prime P) (qr : Prime Q)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) :
    ordI P (Ideal.span {x}) % 2 = ordI Q (Ideal.span {x}) % 2 := by
  classical
  let : P.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsPrime := Ideal.isPrime_of_prime qr
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  have ns : σ • x ≠ 0 := (smul_ne_zero_iff_ne σ).mpr nx
  have e : ordI P (Ideal.span {x}) = ordI Q (Ideal.span {σ • x}) := by
    rw [ordI_mult pr (span_nz nx), ordI_mult qr (span_nz ns),← hσ]
    have hs : Ideal.span {σ • x} = σ • Ideal.span {x} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [hs]
    exact (multiplicity_map_eq (MulSemiringAction.toRingAut Gal(F/E) (Ideal (𝓞 F)) σ)
      (a:=P) (b:=Ideal.span {x})).symm
  obtain ⟨b,hb⟩ := inv σ
  obtain ⟨a,ha⟩ := int_of_square (σ • x * x) (x:=b*(x:F)) (by
    change _ = ((σ • x : 𝓞 F) : F) * (x:F)
    rw [show ((σ • x : 𝓞 F) : F) = σ (x:F) from algebraMap_galRestrict_apply (𝓞 E) σ x,hb]; ring)
  have m := ordI_mul Q (span_nz ns) (span_nz nx)
  rw [Ideal.span_singleton_mul_span_singleton,← ha,← Ideal.span_singleton_pow,ordI_sq] at m
  omega

theorem parity_support [IsGalois E F] (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {x : 𝓞 F} (nx : x ≠ 0) (inv : InvSq E (x:F)) :
    ∃ J : (Ideal (𝓞 E))⁰, ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2 := by
  classical
  let I : Ideal (𝓞 F) := Ideal.span {x}
  let T := (normalizedFactors I).toFinset.filter fun P => ordI P I % 2 = 1
  let S := T.image (Ideal.under (𝓞 E))
  have tp : ∀ P ∈ T, Prime P := fun _ h =>
    prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  have sp : ∀ p ∈ S, Prime p := by
    intro p hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hp
    let : P.IsPrime := Ideal.isPrime_of_prime (tp P hP)
    exact Ideal.prime_of_isPrime (Ideal.under_ne_bot (𝓞 E) (tp P hP).ne_zero) inferInstance
  have nz := Finset.prod_ne_zero_iff.mpr (fun p hp => (sp p hp).ne_zero)
  refine ⟨⟨∏ p ∈ S, p,mem_nonZeroDivisors_of_ne_zero nz⟩, fun P pr => ?_⟩
  change ordI P ((∏ p ∈ S, p).map _) % 2 = ordI P I % 2
  rw [ordI_map_prod ur pr S sp]
  split
  · next h =>
    obtain ⟨Q,hq,eq⟩ := Finset.mem_image.mp h
    exact ((Finset.mem_filter.mp hq).2.symm.trans (ordI_conj nx inv (tp Q hq) pr eq))
  · next h =>
    by_contra bad
    have odd : ordI P I % 2 = 1 := by omega
    apply h
    apply Finset.mem_image_of_mem
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (show 0 < ordI P I by omega)),odd⟩

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

abbrev ClassCode (E : Type) [Field E] [NumberField E] :=
  ClassGroup (𝓞 E) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range

def classCode (I : (Ideal (𝓞 E))⁰) : ClassCode E :=
  QuotientGroup.mk (ClassGroup.mk0 I)

theorem correct_class {I J : (Ideal (𝓞 E))⁰} (e : classCode I = classCode J) :
    ∃ (u : 𝓞 E) (B : (Ideal (𝓞 E))⁰), u ≠ 0 ∧ Ideal.span {u} = I.val * J.val * B.val^2 := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq.mp e
  change c^2 = (ClassGroup.mk0 I)⁻¹ * ClassGroup.mk0 J at hc
  obtain ⟨B,hb⟩ := ClassGroup.mk0_surjective (c * (ClassGroup.mk0 J)⁻¹)
  have one : ClassGroup.mk0 (I*J*B^2) = 1 := by
    rw [map_mul,map_mul,map_pow,hb,mul_pow,hc]
    rw [mul_mul_mul_comm (ClassGroup.mk0 I) (ClassGroup.mk0 J),← mul_assoc,
      mul_inv_cancel_left,← sq,inv_pow,mul_inv_cancel]
  obtain ⟨u,nu,hu⟩ := principal_rep _ one
  exact ⟨u,B,nu,hu⟩

def EvenIdeal (x : 𝓞 F) := ∀ P : Ideal (𝓞 F), Prime P → ordI P (Ideal.span {x}) % 2 = 0

theorem corrected_even {x y : 𝓞 F} (nx : x ≠ 0) (ny : y ≠ 0)
    {I J : (Ideal (𝓞 E))⁰}
    (hx : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (I.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {x}) % 2)
    (hy : ∀ P : Ideal (𝓞 F), Prime P →
      ordI P (J.val.map (algebraMap (𝓞 E) (𝓞 F))) % 2 = ordI P (Ideal.span {y}) % 2)
    (e : classCode I = classCode J) :
    ∃ u : 𝓞 E, u ≠ 0 ∧ EvenIdeal (x*y*algebraMap (𝓞 E) (𝓞 F) u) := by
  obtain ⟨u,B,nu,hu⟩ := correct_class e
  refine ⟨u,nu,fun P pr => ?_⟩
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nz (A : (Ideal (𝓞 E))⁰) : A.val.map f ≠ 0 :=
    Ideal.map_ne_bot_of_ne_bot (nonZeroDivisors.ne_zero A.property)
  have m : Ideal.span {f u} = I.val.map f * J.val.map f * (B.val.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hu,Ideal.map_mul,Ideal.map_mul,Ideal.map_pow]
  have p := hx P pr
  have q := hy P pr
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,m,
    ordI_mul _ (mul_ne_zero (span_nz nx) (span_nz ny))
      (mul_ne_zero (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B))),
    ordI_mul _ (span_nz nx) (span_nz ny),ordI_mul _ (mul_ne_zero (nz I) (nz J)) (pow_ne_zero _ (nz B)),
    ordI_mul _ (nz I) (nz J),ordI_sq]
  unfold f
  omega

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem InvSq.mul {x y : F} (hx : InvSq E x) (hy : InvSq E y) : InvSq E (x*y) := by
  intro σ
  obtain ⟨u,hu⟩ := hx σ
  obtain ⟨v,hv⟩ := hy σ
  exact ⟨u*v,by rw [map_mul,hu,hv]; ring⟩

theorem inv_map (u : 𝓞 E) : InvSq E ((algebraMap (𝓞 E) (𝓞 F) u : 𝓞 F) : F) :=
  fun σ => ⟨1,by rw [one_pow,one_mul]; exact σ.commutes (u:E)⟩

theorem inv_scale {x : F} (hx : InvSq E x) {d : F} (hd : d ≠ 0) : InvSq E (d^2*x) := by
  apply InvSq.mul _ hx
  intro σ
  exact ⟨σ d / d, by rw [map_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd)]⟩

theorem clear_sq {x : F} (nx : x ≠ 0) (hx : InvSq E x) :
    ∃ (z : 𝓞 F) (d : F), z ≠ 0 ∧ d ≠ 0 ∧ (z:F) = d^2*x ∧ InvSq E (z:F) := by
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have nb : (b:F) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  have e : ((a*b : 𝓞 F) : F) = (b:F)^2*x := by
    change (a:F) * (b:F) = _
    change (a:F) / (b:F) = x at eq
    rw [← eq]; field_simp
  refine ⟨a*b,b,?_,nb,e,by rw [e]; exact inv_scale hx nb⟩
  intro h
  rw [h] at e
  exact (mul_ne_zero (pow_ne_zero 2 nb) nx) e.symm

theorem even_twist {x : 𝓞 F} (nx : x ≠ 0) (hx : EvenIdeal x)
    {a : 𝓞 E} (na : a ≠ 0) (sq : ∃ I : Ideal (𝓞 E), Ideal.span {a} = I^2) :
    EvenIdeal (x*algebraMap (𝓞 E) (𝓞 F) a) := by
  obtain ⟨I,hI⟩ := sq
  let f := algebraMap (𝓞 E) (𝓞 F)
  have ne : f a ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr na
  have m : Ideal.span {f a} = (I.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hI,Ideal.map_pow]
  intro P pr
  have h := hx P pr
  rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz nx) (span_nz ne),m,ordI_sq]
  omega

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField nonZeroDivisors

def EvenCode : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ (X : Type) [Finite X] (y : X → 𝓞 F), (∀ i, y i ≠ 0) →
    (∀ i, InvSq E (y i:F)) → (∀ i, EvenIdeal (y i)) →
    ∃ code : X → Fin (2^(finrank ℚ E + finrank ℚ E)),
      ∀ i j, code i = code j → GoodRoot ((y i:F) * (y j:F))

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem ref_choice {X D : Type} (c : X → D) :
    ∃ r : X → X, (∀ x, c x = c (r x)) ∧ ∀ x y, c x = c y → r x = r y := by
  have rep (d : Set.range c) : ∃ x, c x = d.val := d.property
  choose s hs using rep
  exact ⟨fun x => s ⟨c x,x,rfl⟩,fun x => (hs ⟨c x,x,rfl⟩).symm,
    fun x y h => congrArg s (Subtype.ext h)⟩

theorem cancel_card (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    (n h : ℕ) (base : finrank ℚ E ≤ 2)
    (bound : n * Nat.card (TwistIndex E) ≤
      Nat.card (ClassCode E × Fin (2^(finrank ℚ E + finrank ℚ E))) * 2^h) :
    n ≤ 2^(h+2) := by
  rw [twist_index_size,Nat.card_prod,Nat.card_fin,class_cancel,pow_add] at bound
  have pos : 0 < Nat.card (ClTwo E) * 2^finrank ℚ E := Nat.mul_pos Nat.card_pos (by positivity)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left base h))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [pow_add]
  exact bound.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem defect_of_even (localTest : EvenCode) : DefectCount := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur full I _ y ny inv big
  by_contra! bad
  choose z d nz nd ez iz using fun i => clear_sq (ny i) (show InvSq E (y i) from inv i)
  choose J hJ using fun i => parity_support ur (nz i) (iz i)
  let c := fun i => classCode (J i)
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose u nu even using fun i => corrected_even (nz i) (nz (r i)) (hJ i) (hJ (r i)) (hr i)
  obtain ⟨a,na,sa,sep⟩ := twist_family E
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nn {t : 𝓞 E} (nt : t ≠ 0) : f t ≠ 0 :=
    (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr nt
  let w (i : I) := z i * z (r i) * f (u i)
  have nw (i : I) : w i ≠ 0 := mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nn (nu _))
  let X := I × TwistIndex E
  let b (x : X) := w x.1 * f (a x.2)
  have nb (x : X) : b x ≠ 0 := mul_ne_zero (nw _) (nn (na _))
  have ib (x : X) : InvSq E (b x:F) :=
    (((iz x.1).mul (iz (r x.1))).mul (inv_map (u x.1))).mul (inv_map (a x.2))
  have eb (x : X) : EvenIdeal (b x) := even_twist (nw _) (even x.1) (na _) (sa _)
  obtain ⟨k,hk⟩ := localTest E F base pg ur X b nb ib eb
  let t (x : X) := (u x.1:E) * (a x.2:E)
  have nt (x : X) : t x ≠ 0 := mul_ne_zero (fun h => nu _ (Subtype.ext h)) (fun h => na _ (Subtype.ext h))
  have eq (x : X) : (b x:F) = d x.1 ^ 2 * y x.1 * (z (r x.1):F) * algebraMap E F (t x) := by
    unfold t
    rw [map_mul,← ez]
    change (z x.1:F) * (z (r x.1):F) * algebraMap E F (u x.1:E) * algebraMap E F (a x.2:E) = _
    ring
  apply Nat.not_le_of_lt big
  apply cancel_card E _ _ base
  refine twist_bound y ny full bad t nt ?_ (fun x => (c x.1,k x)) ?_
  · rintro i s v ⟨l,hl⟩
    apply sep s v
    have ne : (u i:E) ≠ 0 := fun e => nu _ (Subtype.ext e)
    change l^2 = (u i:E) * (a s:E) * ((u i:E) * (a v:E)) at hl
    exact ⟨l/(u i:E), by rw [div_pow,hl]; field_simp⟩
  intro x v h
  have e := same x.1 v.1 (congrArg Prod.fst h)
  have hv := hk x v (congrArg Prod.snd h)
  have n : (z (r v.1):F) ≠ 0 := fun p => nz _ (Subtype.ext p)
  apply good_remove_square (mul_ne_zero (mul_ne_zero (nd x.1) (nd v.1)) n)
  rw [eq,eq,e] at hv
  convert hv using 1
  rw [map_mul]
  ring

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] [IsTotallyReal F]

theorem real_mul (φ : F →+* ℂ) (x y : F) : (φ (x*y)).re = (φ x).re * (φ y).re := by
  have h : (φ x).im = 0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) x)
  rw [map_mul,Complex.mul_re,h,zero_mul,sub_zero]

theorem sign_code {X : Type} (y : X → 𝓞 F) (inv : ∀ i, InvSq E (y i:F)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ φ : F →+* ℂ, 0 ≤ (φ ((y i:F)*(y j:F))).re := by
  classical
  let D := (E →+* ℂ) → Bool
  have card : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_fun,Fintype.card_bool,NumberField.Embeddings.card]
  let c (i : X) : D := fun ψ => decide (0 ≤ (ComplexEmbedding.lift F ψ (y i:F)).re)
  refine ⟨fun i => Fintype.equivFinOfCardEq card (c i),fun i j h φ => ?_⟩
  let ψ := φ.comp (algebraMap E F)
  let f := ComplexEmbedding.lift F ψ
  have eq : c i = c j := (Fintype.equivFinOfCardEq card).injective h
  have sign : (0 ≤ (f (y i:F)).re) ↔ (0 ≤ (f (y j:F)).re) :=
    decide_eq_decide.mp (congrFun eq ψ)
  have good : 0 ≤ (f ((y i:F)*(y j:F))).re := by
    rw [real_mul]
    by_cases hi : 0 ≤ (f (y i:F)).re
    · exact mul_nonneg hi (sign.mp hi)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge (mt sign.mpr hi))
  obtain ⟨σ,hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq f φ
    (show f.comp (algebraMap E F) = ψ from ComplexEmbedding.lift_comp_algebraMap F ψ)
  obtain ⟨b,hb⟩ := ((inv i).mul (inv j)) σ.symm
  rw [← hσ,RingHom.comp_apply]
  change 0 ≤ (f (σ.symm ((y i:F)*(y j:F)))).re
  rw [hb,real_mul,sq,real_mul]
  exact mul_nonneg (mul_self_nonneg _) good

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

theorem even_square {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x) :
    ∃ J : Ideal (𝓞 F), Ideal.span {x} = J^2 := by
  classical
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors (Ideal.span {x}))
    (k:=2) (fun P hP => Nat.dvd_of_mod_eq_zero (h P (prime_of_normalized_factor _ hP)))
  exact ⟨s.prod,by rw [← prod_normalizedFactors_eq_self (span_nz nx),hs,Multiset.prod_nsmul]⟩

theorem local_generator {J P : Ideal (𝓞 F)} (nj : J ≠ 0) (hp : P ≠ ⊤) :
    ∃ (t : 𝓞 F) (A : Ideal (𝓞 F)), Ideal.span {t} = J*A ∧ ¬A ≤ P := by
  have h : ¬J ≤ J*P := by
    intro h
    have eq := le_antisymm Ideal.mul_le_left h
    exact hp ((mul_left_cancel₀ nj (eq.trans (mul_one _).symm)).trans Ideal.one_eq_top)
  obtain ⟨t,ht,hp'⟩ := Set.not_subset.mp (show ¬(J : Set (𝓞 F)) ⊆ ↑(J*P) from h)
  obtain ⟨A,e⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr ht)
  refine ⟨t,A,e,fun le => hp' ((Ideal.span_singleton_le_iff_mem _).mp ?_)⟩
  rw [e]
  exact Ideal.mul_mono le_rfl le

theorem local_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) :
    ∃ (u : 𝓞 F) (v : F), u ∉ P ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨J,hJ⟩ := even_square nx h
  have nj : J ≠ 0 := by intro e; apply span_nz nx; rw [hJ,e,zero_pow (by decide)]
  obtain ⟨t,A,et,na⟩ := local_generator nj hp.ne_top
  have e : Ideal.span {t^2} = Ideal.span {x} * A^2 := by
    rw [← Ideal.span_singleton_pow,et,mul_pow,hJ]
  have d : x ∣ t^2 := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (e.le.trans Ideal.mul_le_left))
  obtain ⟨u,hu⟩ := d
  rw [hu,← Ideal.span_singleton_mul_span_singleton] at e
  have ne : (x:F) ≠ 0 := fun he => nx (Subtype.ext he)
  refine ⟨u,(t:F)/(x:F),?_,?_⟩
  · intro mem
    have le := (Ideal.span_singleton_le_iff_mem P).mpr mem
    rw [mul_left_cancel₀ (span_nz nx) e,sq,hp.mul_le] at le
    exact le.elim na na
  have eq : (t:F)^2 = (x:F)*(u:F) := congrArg Subtype.val hu
  rw [div_pow,eq]
  field_simp

def DiscAt (P : Ideal (𝓞 F)) (y : F) :=
  ∃ (a b : 𝓞 F) (v : F), v^2*y = ((a^2-4*b : 𝓞 F) : F) ∧ a^2-4*b ∉ P

theorem odd_disc {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) (odd : (2 : 𝓞 F) ∉ P) : DiscAt P (x:F) := by
  obtain ⟨u,v,nu,hv⟩ := local_unit nx h P hp
  refine ⟨0,-u,2*v,?_,?_⟩
  · change (2*v)^2*(x:F) = (0:F)^2-4*(-(u:F))
    rw [mul_pow,mul_assoc,hv]; ring
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_neg,sub_neg_eq_add,zero_add]
  intro mem
  have four := (hp.mem_or_mem mem).resolve_right nu
  exact odd ((hp.pow_mem_iff_mem 2 (by decide)).mp (by norm_num; exact four))

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors Pointwise
variable {F : Type} [Field F] [NumberField F]

theorem away_factor {Q I : Ideal (𝓞 F)} (pr : Prime Q) (ne : I ≠ 0) :
    ∃ A : Ideal (𝓞 F), I = Q^ordI Q I * A ∧ ¬A ≤ Q := by
  rw [ordI_mult pr ne]
  obtain ⟨A,h,n⟩ := (FiniteMultiplicity.of_prime_left pr ne).exists_eq_pow_mul_and_not_dvd
  exact ⟨A,h,mt Ideal.dvd_iff_le.mpr n⟩

theorem clear_congr {Q : Ideal (𝓞 F)} (pr : Prime Q) {e : ℕ}
    (he : ordI Q (Ideal.span {(2:𝓞 F)}) = e) {y : F} (a u : 𝓞 F) (v : F)
    (nu : u ∉ Q) (hv : v^2*y = (u:F)) (cong : a^2-u ∈ Q^(2*e)) :
    DiscAt Q y := by
  obtain ⟨A,ha,na⟩ := away_factor pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))
  rw [he] at ha
  obtain ⟨d,hd,nd⟩ := Set.not_subset.mp (show ¬(A:Set (𝓞 F)) ⊆ ↑Q from na)
  have div : (4:𝓞 F) ∣ d^2 * (a^2-u) := by
    apply Ideal.mem_span_singleton.mp
    rw [show (4:𝓞 F) = 2^2 by norm_num,← Ideal.span_singleton_pow,ha,mul_pow,← pow_mul,
      Nat.mul_comm e 2,mul_comm]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hd 2) cong
  obtain ⟨b,hb⟩ := div
  have eq : (d*a)^2-4*b = d^2*u := by rw [← hb]; ring
  refine ⟨d*a,b,(d:F)*v,?_,?_⟩
  · rw [eq,mul_pow,mul_assoc,hv]; rfl
  rw [eq]
  have p := Ideal.isPrime_of_prime pr
  exact fun h => nd ((p.pow_mem_iff_mem 2 (by decide)).mp ((p.mem_or_mem h).resolve_right nu))

theorem disc_transfer {E : Type} [Field E] [NumberField E] [Algebra E F] [IsGalois E F]
    {y : F} (inv : InvSq E y) {P Q : Ideal (𝓞 F)} (p : P.IsPrime) (q : Q.IsPrime)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) (h : DiscAt P y) : DiscAt Q y := by
  classical
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  obtain ⟨a,b,v,hv,ne⟩ := h
  obtain ⟨c,hc⟩ := inv σ
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) σ
  have he : f (a^2-4*b) = (f a)^2-4*(f b) := by rw [map_sub,map_pow,map_mul,map_ofNat]
  refine ⟨f a,f b,σ v*c,?_,?_⟩
  · rw [← he,mul_pow,mul_assoc,← hc,← map_pow,← map_mul,hv]
    exact (algebraMap_galRestrict_apply (𝓞 E) σ _).symm
  rw [← he,← hσ]
  exact fun h => ne (Ideal.smul_mem_pointwise_smul_iff.mp (show σ • (a^2-4*b) ∈ σ • P from h))

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def Parameter (Q : Ideal (𝓞 F)) (π : 𝓞 F) :=
  ∃ A : Ideal (𝓞 F), Ideal.span {π} = Q*A ∧ ¬ A ≤ Q

theorem Parameter.mem {π : 𝓞 F} (p : Parameter Q π) : π ∈ Q := by
  obtain ⟨A,h,-⟩ := p
  exact (Ideal.span_singleton_le_iff_mem _).mp (h.le.trans Ideal.mul_le_left)

theorem Parameter.power {π : 𝓞 F} (p : Parameter Q π) (pr : Q.IsPrime) (k : ℕ) :
    ∃ A : Ideal (𝓞 F), Ideal.span {π^k} = Q^k*A ∧ ¬ A ≤ Q := by
  obtain ⟨A,h,n⟩ := p
  refine ⟨A^k,by rw [← Ideal.span_singleton_pow,h,mul_pow],?_⟩
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (A:Set (𝓞 F)) ⊆ ↑Q from n)
  exact fun le => nx (pr.mem_of_pow_mem k (le (Ideal.pow_mem_pow hx k)))

theorem digit_exists {π : 𝓞 F} (p : Parameter Q π) (m : Q.IsMaximal) {k : ℕ}
    {x : 𝓞 F} (hx : x ∈ Q^k) :
    ∃ b : 𝓞 F, x-π^k*b ∈ Q^(k+1) := by
  obtain ⟨A,h,n⟩ := p.power m.isPrime k
  have sup : Q ⊔ A = ⊤ := by
    by_contra ne
    exact n (le_sup_right.trans (m.eq_of_le ne le_sup_left).ge)
  obtain ⟨q,hq,a,ha,e⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr sup)
  have d : π^k ∣ x*a := Ideal.mem_span_singleton.mp (by rw [h]; exact Ideal.mul_mem_mul hx ha)
  obtain ⟨b,hb⟩ := d
  refine ⟨b,?_⟩
  rw [← hb,show x-x*a = x*q by linear_combination -x*e,pow_succ]
  exact Ideal.mul_mem_mul hx hq

theorem digit_cancel {π : 𝓞 F} (p : Parameter Q π) (pr : Prime Q) {k : ℕ}
    {x : 𝓞 F} (hx : π^k*x ∈ Q^(k+1)) : x ∈ Q := by
  have q := Ideal.isPrime_of_prime pr
  obtain ⟨A,h,n⟩ := p.power q k
  have le := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_mul_span_singleton,h,mul_assoc,pow_succ] at le
  have d := Ideal.dvd_iff_le.mpr le
  obtain ⟨z,hz⟩ := d
  rw [mul_assoc] at hz
  have c : Q ∣ A * Ideal.span {x} := ⟨z,mul_left_cancel₀ (pow_ne_zero k pr.ne_zero) hz⟩
  exact (Ideal.span_singleton_le_iff_mem _).mp ((q.mul_le.mp (Ideal.dvd_iff_le.mp c)).resolve_left n)

theorem base_parameter {E : Type} [Field E] [NumberField E] [Algebra E F]
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) (pr : Prime Q) :
    ∃ t : 𝓞 E, Parameter Q (algebraMap (𝓞 E) (𝓞 F) t) := by
  let q := Q.under (𝓞 E)
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  have nq : q ≠ 0 := Ideal.under_ne_bot (𝓞 E) pr.ne_zero
  have pq := Ideal.prime_of_isPrime nq (inferInstance : q.IsPrime)
  obtain ⟨t,A,ht,na⟩ := local_generator nq (Ideal.isPrime_of_prime pq).ne_top
  let f := algebraMap (𝓞 E) (𝓞 F)
  obtain ⟨B,hb,nb⟩ := away_factor pr (show q.map f ≠ 0 from Ideal.map_ne_bot_of_ne_bot nq)
  have e : ordI Q (q.map f) = 1 := by rw [ordI_map_prime ur pr pq,if_pos rfl]
  rw [e,pow_one] at hb
  refine ⟨t,B*A.map f,?_,?_⟩
  · rw [← Set.image_singleton,← Ideal.map_span,ht,Ideal.map_mul,hb,mul_assoc]
  intro h
  exact na (Ideal.map_le_iff_le_comap.mp (((Ideal.isPrime_of_prime pr).mul_le.mp h).resolve_left nb))

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def OddStep (Q : Ideal (𝓞 F)) (k : ℕ) :=
  (k = 1 ∧ (2:𝓞 F) ∈ Q) ∨ (k = 3 ∧ (2:𝓞 F) ∈ Q^2)

theorem sq_in_three (pr : Prime Q) {x : 𝓞 F} (hx : x^2 ∈ Q^3) : x ∈ Q^2 := by
  by_cases n : x = 0
  · simp [n]
  have s := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_pow] at s
  have f := FiniteMultiplicity.of_prime_left pr (span_nz n)
  have g := FiniteMultiplicity.of_prime_left pr (pow_ne_zero 2 (span_nz n))
  have d := g.pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr s)
  rw [← ordI_mult pr (pow_ne_zero 2 (span_nz n)),ordI_sq,ordI_mult pr (span_nz n)] at d
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    (f.pow_dvd_iff_le_multiplicity.mpr (by omega)))

set_option maxHeartbeats 600000 in
theorem sq_lift (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 F} (h : t^2-1 ∈ Q^k) : t^2-1 ∈ Q^(k+1) := by
  have h2 : (2:𝓞 F) ∈ Q := by
    rcases step with ⟨_,hs⟩|⟨_,hs⟩
    · exact hs
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hs
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have e : (t-1)^2 = (t^2-1)-2*(t-1) := by ring
  have mem : t-1 ∈ Q := (Ideal.isPrime_of_prime pr).mem_of_pow_mem 2 (by
    rw [e]
    exact Q.sub_mem (Ideal.pow_le_self nk h) (Ideal.mul_mem_right _ _ h2))
  have back : t^2-1 = (t-1)^2+2*(t-1) := by ring
  rcases step with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · rw [back]
    exact Ideal.add_mem _ (Ideal.pow_mem_pow mem 2) (by rw [show 1+1=2 by decide,sq]; exact Ideal.mul_mem_mul hs mem)
  have b : t-1 ∈ Q^2 := sq_in_three pr (by
    rw [e]
    exact Ideal.sub_mem _ h (by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul hs mem))
  rw [back,show 3+1=2+2 by decide,pow_add]
  exact Ideal.add_mem _ (by rw [sq (t-1)]; exact Ideal.mul_mem_mul b b) (Ideal.mul_mem_mul hs b)

theorem near_mul {I : Ideal (𝓞 F)} {u v : 𝓞 F} (hu : u-1 ∈ I) (hv : v-1 ∈ I) :
    u*v-1 ∈ I := by
  rw [show u*v-1 = u*(v-1)+(u-1) by ring]
  exact I.add_mem (I.mul_mem_left _ hv) hu

theorem near_unit (pr : Prime Q) {k : ℕ} (nk : k ≠ 0) {u : 𝓞 F} (hu : u-1 ∈ Q^k) : u ∉ Q := by
  intro h
  have one := Q.sub_mem h (Ideal.pow_le_self nk hu)
  rw [sub_sub_cancel] at one
  exact (Ideal.isPrime_of_prime pr).ne_top ((Ideal.eq_top_iff_one Q).mpr one)

theorem near_cancel (pr : Prime Q) {u x : 𝓞 F} (nu : u ∉ Q) {k : ℕ}
    (h : u*x ∈ Q^k) : x ∈ Q^k := by
  by_cases nx : x = 0
  · simp [nx]
  have n := span_nz (show u ≠ 0 from fun e => nu (by rw [e]; exact Q.zero_mem))
  have m := span_nz nx
  have a := (Ideal.span_singleton_le_iff_mem _).mpr h
  rw [← Ideal.span_singleton_mul_span_singleton] at a
  have b := (FiniteMultiplicity.of_prime_left pr (mul_ne_zero n m)).pow_dvd_iff_le_multiplicity.mp
    (Ideal.dvd_iff_le.mpr a)
  have z : ordI Q (Ideal.span {u}) = 0 := by
    apply Multiset.count_eq_zero.mpr
    exact fun h => nu ((Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)))
  rw [← ordI_mult pr (mul_ne_zero n m),ordI_mul _ n m,z,zero_add,ordI_mult pr m] at b
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    ((FiniteMultiplicity.of_prime_left pr m).pow_dvd_iff_le_multiplicity.mpr b))

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem fixed_digit (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (σ : Gal(F/E)) (f : 𝓞 F ≃+* 𝓞 F) (hf : ∀ x, (f x:F) = σ (x:F))
    (stab : Q.map f = Q) {π : 𝓞 F} (p : Parameter Q π) (fix : f π = π)
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-π^k*b ∈ Q^(k+1)) : f b - b ∈ Q := by
  have act {x : 𝓞 F} {n : ℕ} (h : x ∈ Q^n) : f x ∈ Q^n := by
    have e := Ideal.mem_map_of_mem f h
    rwa [Ideal.map_pow,stab] at e
  have fm := act mem
  rw [map_sub,map_one] at fm
  obtain ⟨a,ha⟩ := inv σ
  obtain ⟨t,ht⟩ := int_of_square (f u * u) (x:=a*(u:F)) (by
    change _ = (f u:F) * (u:F)
    rw [hf,ha]; ring)
  have h := sq_lift pr step (t:=t) (by rw [ht]; exact near_mul fm mem)
  rw [ht] at h
  have g := sq_lift pr step (t:=u) (by rw [sq]; exact near_mul mem mem)
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have sub : f u - u ∈ Q^(k+1) := by
    apply near_cancel pr (near_unit pr nk mem)
    rw [show u*(f u-u) = (f u*u-1)-(u^2-1) by ring]
    exact Ideal.sub_mem _ h g
  have fb := act hb
  rw [map_sub,map_sub,map_one,map_mul,map_pow,fix] at fb
  apply digit_cancel p pr (k:=k)
  rw [show π^k*(f b-b) = (f u-u)-((f u-1-π^k*f b)-(u-1-π^k*b)) by ring]
  exact Ideal.sub_mem _ sub (Ideal.sub_mem _ fb hb)

theorem fixed_residue [IsGalois E F] (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 E} (p : Parameter Q (algebraMap (𝓞 E) (𝓞 F) t))
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-(algebraMap (𝓞 E) (𝓞 F) t)^k*b ∈ Q^(k+1)) :
    let z := Ideal.Quotient.mk Q b
    z ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = z := by
  classical
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let : Q.LiesOver P := ⟨rfl⟩
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Fintype.ofFinite (𝓞 F ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 E ⧸ P) (𝓞 F ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(F/E) P Q frob
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) τ.val
  have h := fixed_digit pr step τ.val f (fun x => algebraMap_galRestrict_apply (𝓞 E) τ.val x)
    (show Q.map f = Q from τ.property) p
    (Subtype.ext ((algebraMap_galRestrict_apply (𝓞 E) τ.val (algebraMap (𝓞 E) (𝓞 F) t)).trans (τ.val.commutes (t:E)))) inv mem hb
  have e : Ideal.Quotient.mk Q (τ • b) = Ideal.Quotient.mk Q b := Ideal.Quotient.eq.mpr h
  rw [← Ideal.Quotient.stabilizerHom_apply Q P Gal(F/E) τ b,hτ,
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply] at e
  change (Ideal.Quotient.mk Q b)^Nat.card (𝓞 E ⧸ P) = _
  rwa [Nat.card_eq_fintype_card]

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem fixed_labels {K X : Type} [Field K] {n : ℕ} (hn : 1 < n)
    (z : X → K) (hz : ∀ i, (z i)^n = z i) :
    ∃ c : X → Fin n, ∀ i j, c i = c j → z i = z j := by
  classical
  let f : Polynomial K := Polynomial.X^n - Polynomial.X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  let S := f.roots.toFinset
  have size : Fintype.card S ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have mem (i : X) : z i ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr
    (by simp [Polynomial.IsRoot,f,hz]))
  exact ⟨fun i => e ⟨z i,mem i⟩,fun i j h => congrArg Subtype.val (e.injective h)⟩

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem digit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q^k) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E))),
      ∀ i j, c i = c j → u i * u j - 1 ∈ Q^(k+1) := by
  classical
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Ideal.Quotient.field Q
  obtain ⟨t,p⟩ := base_parameter ur pr
  let π := algebraMap (𝓞 E) (𝓞 F) t
  choose b hb using fun i => digit_exists p (inferInstance : Q.IsMaximal) (mem i)
  have large : 1 < Nat.card (𝓞 E ⧸ P) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨c,hc⟩ := fixed_labels large (fun i => Ideal.Quotient.mk Q (b i))
    (fun i => fixed_residue pr step p (inv i) (mem i) (hb i))
  refine ⟨c,fun i j e => ?_⟩
  have a := Ideal.Quotient.eq.mp (hc i j e)
  have m : π^k*(b i-b j) ∈ Q^(k+1) := by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem _) a
  have diff : u i-u j ∈ Q^(k+1) := by
    rw [show u i-u j = ((u i-1-π^k*b i)-(u j-1-π^k*b j))+π^k*(b i-b j) by ring]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (hb i) (hb j)) m
  have sqj := sq_lift pr step (t:=u j) (by rw [sq]; exact near_mul (mem j) (mem j))
  rw [show u i*u j-1 = (u i-u j)*u j+((u j)^2-1) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ diff) sqj

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem square_surj {K : Type} [Field K] [Finite K] (two : (2:K) = 0) (x : K) :
    ∃ t : K, t^2 = x := by
  apply Finite.surjective_of_injective (f:=fun t : K => t^2) _ x
  intro a b h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  rw [e]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,two,zero_mul])

theorem residue_normalize (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) {u : 𝓞 F} (nu : u ∉ Q) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q := by
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by rw [← map_ofNat f 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr two
  have ne : f u ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp nu
  obtain ⟨t,ht⟩ := square_surj z (f u)⁻¹
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨a,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow,ht,map_one]
  exact inv_mul_cancel₀ ne

theorem adjust_second (pr : Prime Q) (two : (2:𝓞 F) ∈ Q^2)
    {u : 𝓞 F} (hu : u-1 ∈ Q^2) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q^3 := by
  let m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) two)
  obtain ⟨π,A,hπ,nA⟩ := local_generator pr.ne_zero m.ne_top
  have p : Parameter Q π := ⟨A,hπ,nA⟩
  obtain ⟨b,hb⟩ := digit_exists p m hu
  obtain ⟨t,ht⟩ := square_surj z (-f b)
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective t
  have cc : c^2+b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_add,map_pow,ht]; exact neg_add_cancel _)
  let w := π*c
  have mw : w ∈ Q := Ideal.mul_mem_right _ _ p.mem
  have cross : 2*w ∈ Q^3 := by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul two mw
  have sum : w^2+(u-1) ∈ Q^3 := by
    rw [show w^2+(u-1) = π^2*(c^2+b)+(u-1-π^2*b) by unfold w; ring]
    apply Ideal.add_mem _ _ hb
    rw [pow_succ Q 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem 2) cc
  have prod : w^2*(u-1) ∈ Q^3 := by
    rw [show 3=2+1 by decide,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow mw 2) (Ideal.pow_le_self (by decide : 2 ≠ 0) hu)
  refine ⟨1+w,?_⟩
  rw [show (1+w)^2*u-1 = (2*w)*u+(w^2+(u-1))+w^2*(u-1) by ring]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ cross) sum) prod

end SawinTower

end
end

section
/-! One or two residue digits at the chosen prime, depending on the
absolute ramification index. Multiply by a common reference in each fiber. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem unit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (two : (2:𝓞 F) ∈ Q^e)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → ∃ a : 𝓞 F, a^2*(u i*u j)-1 ∈ Q^(2*e) := by
  classical
  have step : OddStep Q 1 := Or.inl ⟨rfl,Ideal.pow_le_self (by omega : e ≠ 0) two⟩
  obtain ⟨c,hc⟩ := digit_code ur pr step u inv (fun i => by rw [pow_one]; exact mem i)
  rcases he with rfl|rfl
  · rw [pow_one]
    refine ⟨c,fun i j h => ⟨1,?_⟩⟩
    rw [one_pow,one_mul]; exact hc i j h
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose a ha using fun i => adjust_second pr two (hc _ _ (hr i))
  let w := fun i => a i ^ 2 * (u i*u (r i))
  have nw (i : X) : w i ∉ Q := near_unit pr (by decide : 3 ≠ 0) (ha i)
  have na (i : X) : (a i:F) ≠ 0 := by
    intro h
    have eq : a i = 0 := Subtype.ext h
    apply nw i
    simp [w,eq]
  have iw (i : X) : InvSq E (w i:F) := inv_scale ((inv i).mul (inv (r i))) (na i)
  obtain ⟨d,hd⟩ := digit_code ur pr (k:=3) (Or.inr ⟨rfl,two⟩) w iw ha
  let n := Nat.card (𝓞 E ⧸ Q.under (𝓞 E))
  have card : Fintype.card (Fin n × Fin n) = n^2 := by simp [sq]
  let l := Fintype.equivFinOfCardEq card
  refine ⟨fun i => l (c i,d i),fun i j h => ?_⟩
  have eq : (c i,d i) = (c j,d j) := l.injective h
  have er := same i j (congrArg Prod.fst eq)
  have m := hd i j (congrArg Prod.snd eq)
  unfold w at m
  rw [er] at m
  refine ⟨a i*a j*u (r j),?_⟩
  rw [show (a i*a j*u (r j))^2*(u i*u j) =
    a i^2*(u i*u (r j))*(a j^2*(u j*u (r j))) by ring]
  exact m

theorem normalize_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) :
    ∃ (u : 𝓞 F) (v : F), u-1 ∈ Q ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨z,w,nz,hw⟩ := local_unit nx h Q m.isPrime
  obtain ⟨a,ha⟩ := residue_normalize m two nz
  exact ⟨a^2*z,(a:F)*w,ha,by rw [mul_pow,mul_assoc,hw]; rfl⟩

theorem place_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (val : ordI Q (Ideal.span {(2:𝓞 F)}) = e)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → DiscAt Q ((y i:F)*(y j:F)) := by
  have two : (2:𝓞 F) ∈ Q^e := by
    rw [← val,ordI_mult pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))]
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _))
  have m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  choose u v mem hv using fun i => normalize_unit (ny i) (ev i) m (Ideal.pow_le_self (by omega : e ≠ 0) two)
  have iv (i : X) : InvSq E (u i:F) := by
    rw [← hv]
    apply inv_scale (inv i)
    intro h
    have eq : u i = 0 := Subtype.ext (show (u i:F) = 0 by rw [← hv,h]; simp)
    exact near_unit pr (by decide : 1 ≠ 0) (by rw [pow_one]; exact mem i : u i-1 ∈ Q^1)
      (eq.symm ▸ Q.zero_mem)
  obtain ⟨c,hc⟩ := unit_code ur pr he two u iv mem
  refine ⟨c,fun i j h => ?_⟩
  obtain ⟨a,ha⟩ := hc _ _ h
  refine clear_congr pr val 1 (a^2*(u i*u j)) ((a:F)*(v i*v j))
    (near_unit pr (by omega : 2*e ≠ 0) ha) ?_ ?_
  · rw [mul_pow,mul_pow,mul_assoc,mul_mul_mul_comm (v i^2) (v j^2),hv,hv]; rfl
  rw [one_pow,← neg_sub]
  exact (Q^(2*e)).neg_mem ha

end SawinTower

end
end

section
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

abbrev twoZ : Ideal ℤ := Ideal.span {(2:ℤ)}

theorem two_max : twoZ.IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2:ℤ))).isMaximal (by simp [twoZ])

theorem two_over {Q : Ideal (𝓞 F)} (pr : Q.IsPrime) (two : (2:𝓞 F) ∈ Q) : Q.LiesOver twoZ := by
  apply (Ideal.liesOver_iff _ _).mpr
  apply two_max.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change algebraMap ℤ (𝓞 F) 2 ∈ Q
  simpa using two

theorem two_ord (Q : Ideal (𝓞 F)) [Q.LiesOver twoZ] :
    ordI Q (Ideal.span {(2:𝓞 F)}) = Q.ramificationIdx ℤ := by
  have h : twoZ.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(2:𝓞 F)} := by
    rw [twoZ,Ideal.map_span,Set.image_singleton,map_ofNat]
  have n : twoZ.map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by rw [h]; simp
  rw [← h,Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count twoZ Q n]
  rfl

abbrev Dyad (E : Type) [Field E] [NumberField E] := ↥(twoZ.primesOver (𝓞 E))

def weight (P : Dyad E) := P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ

theorem dyad_sum (E : Type) [Field E] [NumberField E] [Fintype (Dyad E)] :
    ∑ P : Dyad E, weight P = finrank ℚ E := by
  let : twoZ.IsPrime := two_max.isPrime
  exact (Ideal.sum_ramification_inertia_eq_finrank twoZ (𝓞 E)).trans (RingOfIntegers.rank E)

theorem dyad_small (base : finrank ℚ E ≤ 2) (P : Dyad E) :
    P.val.ramificationIdx ℤ = 1 ∨ P.val.ramificationIdx ℤ = 2 := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  have h : weight P ≤ ∑ p : Dyad E, weight p :=
    Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ P)
  rw [dyad_sum] at h
  have a := Ideal.ramificationIdx_pos P.val ℤ
  have b := Ideal.inertiaDeg_pos P.val ℤ
  have le := (Nat.le_mul_of_pos_right (P.val.ramificationIdx ℤ) b).trans h
  omega

theorem dyad_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i))
    (P : Dyad E) :
    ∃ c : X → Fin (2^weight P), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q.under (𝓞 E) = P.val → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  obtain ⟨R⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) P.val
  let : R.val.LiesOver twoZ := Ideal.LiesOver.trans R.val P.val _
  have nr : R.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p:=twoZ) (by simp [twoZ]) R.val
  have pr := Ideal.prime_of_isPrime nr (inferInstance : R.val.IsPrime)
  have val := two_ord R.val
  rw [Ideal.ramificationIdx_tower (R:=ℤ) P.val R.val,local_index_one ur R.val,mul_one] at val
  have e : R.val.under (𝓞 E) = P.val := (Ideal.over_def R.val P.val).symm
  have np := Ideal.ne_bot_of_mem_primesOver (show twoZ ≠ ⊥ by simp [twoZ]) P.property
  let : P.val.IsMaximal := (inferInstance : P.val.IsPrime).isMaximal np
  have card : Nat.card (𝓞 E ⧸ R.val.under (𝓞 E)) ^ P.val.ramificationIdx ℤ = 2^weight P := by
    rw [e,residue_card Nat.prime_two,← pow_mul,Nat.mul_comm]
    rfl
  obtain ⟨c,hc⟩ := place_code ur pr (dyad_small base P) val y ny inv ev
  refine ⟨fun i => Fin.cast card (c i),fun i j h Q q eq => ?_⟩
  exact disc_transfer ((inv i).mul (inv j)) (Ideal.isPrime_of_prime pr) q (e.trans eq.symm)
    (hc i j (Fin.ext (congrArg (Fin.val (n:=2^weight P)) h)))

theorem finite_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsMaximal → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  choose c hc using dyad_code base ur y ny inv ev
  let D := (P : Dyad E) → Fin (2^weight P)
  have size : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum,dyad_sum]
  let l := Fintype.equivFinOfCardEq size
  refine ⟨fun i => l (fun P => c P i),fun i j h Q m => ?_⟩
  by_cases two : (2:𝓞 F) ∈ Q
  · let : Q.LiesOver twoZ := two_over m.isPrime two
    let P := Q.under (𝓞 E)
    let : P.LiesOver twoZ := Ideal.LiesOver.tower_bot Q P _
    let p : Dyad E := ⟨P,inferInstance,inferInstance⟩
    exact hc p i j (congrFun (l.injective h) p) Q m.isPrime rfl
  have ev' : EvenIdeal (y i * y j) := by
    intro P pr
    rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz (ny i)) (span_nz (ny j))]
    have a := ev i P pr
    have b := ev j P pr
    omega
  exact odd_disc (mul_ne_zero (ny i) (ny j)) ev' Q m.isPrime two

theorem even_code_proved : EvenCode := by
  classical
  intro E F _ _ _ _ _ _ _ _ base _ ur X _ y ny inv ev
  obtain ⟨a,ha⟩ := sign_code y inv
  obtain ⟨b,hb⟩ := finite_code base ur y ny inv ev
  let n := 2^finrank ℚ E
  have size : Fintype.card (Fin n × Fin n) = 2^(finrank ℚ E + finrank ℚ E) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
  let l := Fintype.equivFinOfCardEq size
  exact ⟨fun i => l (a i,b i),fun i j h =>
    ⟨ha i j (congrArg Prod.fst (l.injective h)),hb i j (congrArg Prod.snd (l.injective h))⟩⟩

theorem defect_proved : DefectCount := defect_of_even even_code_proved

end SawinTower

end
end

section
namespace SawinTower

theorem from_sign_splitting (split : SignSplitting) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_arithmetic split defect_proved

end SawinTower
end

section
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]

theorem tag_mul (x y : M) : Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y := rfl
theorem tag_div (x y : M) : Additive.ofMul (x/y) = Additive.ofMul x - Additive.ofMul y := rfl

def Cycle (C : G → G → M) :=
  ∀ g h k, C g h * C (g*h) k = g • C h k * C g (h*k)

def delta (b : G → M) (g h : G) := b g * (g • b h) / b (g*h)

def changeBy (C : G → G → M) (b : G → M) (g h : G) :=
  C g h / delta b g h

theorem act_div (g : G) (x y : M) : g • (x/y) = g • x / g • y := by
  rw [div_eq_mul_inv,smul_mul',smul_inv',div_eq_mul_inv]

theorem delta_cycle (b : G → M) : Cycle (delta b) := by
  intro g h k
  simp only [delta,act_div,smul_mul',mul_smul,mul_assoc]
  apply Additive.ofMul.injective
  simp only [tag_mul,tag_div]
  abel

theorem change_cycle {C : G → G → M} (h : Cycle C) (b : G → M) : Cycle (changeBy C b) := by
  intro x y z
  unfold changeBy
  rw [act_div,div_mul_div_comm,div_mul_div_comm,h,delta_cycle]

theorem change_mul (C : G → G → M) (a b : G → M) :
    changeBy C (a*b) = changeBy (changeBy C a) b := by
  funext x y
  simp only [changeBy,delta,Pi.mul_apply,smul_mul']
  apply Additive.ofMul.injective
  simp only [tag_mul,tag_div]
  abel

theorem cycle_one {C : G → G → M} (h : Cycle C) (g : G) :
    C 1 g = C 1 1 ∧ C g 1 = g • C 1 1 := by
  have a := h 1 1 g
  rw [one_mul,one_mul,one_smul] at a
  have b := h g 1 1
  rw [mul_one,one_mul] at b
  exact ⟨(mul_right_cancel a).symm,mul_right_cancel b⟩

theorem right_extend (π : G →* B) (sur : Function.Surjective π)
    {C : G → G → M} (h : Cycle C) (a : G → M)
    (ha : ∀ x y, π x = 1 → π y = 1 → C x y = delta a x y) :
    ∃ b : G → M, ∀ g k, π k = 1 → changeBy C b g k = 1 := by
  classical
  let s := Function.surjInv sur
  have hs (x : B) : π (s x) = x := Function.surjInv_eq sur x
  let r (g : G) := s (π g)
  let t (g : G) := (r g)⁻¹*g
  have ht (g : G) : π (t g) = 1 := by unfold t r; rw [map_mul,map_inv,hs,inv_mul_cancel]
  let b (g : G) := a (r g) * (r g • a (t g)) / C (r g) (t g)
  have bk (k : G) (hk : π k = 1) : b k = a k := by
    have hr : π (r k) = 1 := (hs _).trans hk
    unfold b
    rw [ha _ _ hr (ht k),delta,show r k * t k = k from mul_inv_cancel_left _ _]
    apply Additive.ofMul.injective
    simp only [tag_mul,tag_div]
    abel
  refine ⟨b,fun g k hk => div_eq_one.mpr ?_⟩
  have hr : r (g*k) = r g := by unfold r; rw [map_mul,hk,mul_one]
  have st : t (g*k) = t g*k := by unfold t; rw [hr,mul_assoc]
  have e : r g * t g = g := mul_inv_cancel_left _ _
  have z := h (r g) (t g) k
  rw [e,ha _ _ (ht g) hk,delta,act_div,smul_mul',← mul_smul,e] at z
  rw [delta,bk k hk]
  unfold b
  rw [hr,st]
  apply Additive.ofMul.injective
  have hz := congrArg Additive.ofMul z
  simp only [tag_mul,tag_div] at hz ⊢
  rw [show Additive.ofMul (C g k) = _ from eq_sub_of_add_eq' hz]
  abel

end SawinTower.Factor
end

section
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]
  {π : G →* B} {C : G → G → M}

def RightTrivial (π : G →* B) (C : G → G → M) := ∀ g k, π k = 1 → C g k = 1
def LeftTrivial (π : G →* B) (C : G → G → M) := ∀ k g, π k = 1 → C k g = 1

theorem right_const (h : Cycle C) (r : RightTrivial π C) (g : G) {x y : G}
    (eq : π x = π y) : C g x = C g y := by
  have n : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have e := h g x (x⁻¹*y)
  rwa [r _ _ n,r _ _ n,smul_one,mul_one,one_mul,mul_inv_cancel_left] at e

theorem mixed (h : Cycle C) (r : RightTrivial π C) (g : G) :
    groupCohomology.IsMulCocycle₁ (fun x : π.ker => C x.val g) := by
  intro x y
  have e := h x.val y.val g
  rw [r _ _ y.property,one_mul,right_const h r x.val
    (show π (y.val*g) = π g by rw [map_mul,show π y.val = 1 from y.property,one_mul])] at e
  exact e

def HilbertKernel (π : G →* B) (M : Type) [CommGroup M] [MulDistribMulAction G M] :=
  ∀ f : π.ker → M, groupCohomology.IsMulCocycle₁ f → groupCohomology.IsMulCoboundary₁ f

theorem both_sides (sur : Function.Surjective π) (hil : HilbertKernel π M)
    (h : Cycle C) (r : RightTrivial π C) :
    ∃ b : G → M, RightTrivial π (changeBy C b) ∧ LeftTrivial π (changeBy C b) := by
  classical
  let s := Function.surjInv sur
  have hs (x : B) : π (s x) = x := Function.surjInv_eq sur x
  choose a ha using fun x : B => hil _ (mixed h r (s x))
  let b (g : G) := a (π g) / a 1
  have bk (k : G) (hk : π k = 1) : b k = 1 := by unfold b; rw [hk,div_self']
  refine ⟨b,fun g k hk => ?_,fun k g hk => ?_⟩
  · rw [changeBy,r _ _ hk,delta,bk k hk,smul_one,mul_one,
      show b (g*k) = b g by unfold b; rw [map_mul,hk,mul_one],div_self',div_self']
  have e (x : B) : k • a x / a x = C k (s x) := ha x ⟨k,hk⟩
  have f := e 1
  rw [r _ _ (hs 1),div_eq_one] at f
  rw [changeBy,div_eq_one,delta,bk k hk,one_mul,
    show b (k*g) = b g by unfold b; rw [map_mul,hk,one_mul]]
  unfold b
  rw [act_div,f,div_div_div_cancel_right,e,right_const h r k (hs (π g))]

theorem descended (sur : Function.Surjective π) (hil : HilbertKernel π M)
    (h : Cycle C) (a : G → M) (ha : ∀ x y, π x = 1 → π y = 1 → C x y = delta a x y) :
    ∃ b : G → M, RightTrivial π (changeBy C b) ∧ LeftTrivial π (changeBy C b) := by
  obtain ⟨u,hu⟩ := right_extend π sur h a ha
  obtain ⟨v,hv⟩ := both_sides sur hil (change_cycle h u) hu
  exact ⟨u*v,by rw [change_mul]; exact hv⟩

theorem left_const (h : Cycle C) (r : RightTrivial π C) (l : LeftTrivial π C)
    {x y : G} (eq : π x = π y) (g : G) : C x g = C y g := by
  have n : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have e := h x (x⁻¹*y) g
  rw [r _ _ n,l _ _ n,smul_one,one_mul,one_mul,mul_inv_cancel_left,right_const h r x
    (show π (x⁻¹*y*g) = π g by rw [map_mul,n,one_mul])] at e
  exact e.symm

end SawinTower.Factor
end

section
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]
  {π : G →* B} {C : G → G → M}

theorem two_same (card : Nat.card B = 2) {x y : B} (hx : x ≠ 1) (hy : y ≠ 1) : x = y :=
  ((Nat.card_eq_two_iff' 1).mp card).unique hx hy

theorem two_prod (card : Nat.card B = 2) {x y : B} (hx : x ≠ 1) (hy : y ≠ 1) : x*y = 1 := by
  rw [two_same card hx hy,← sq,← card]
  exact pow_card_eq_one'

theorem parameter (card : Nat.card B = 2) (sur : Function.Surjective π)
    (h : Cycle C) (r : RightTrivial π C) (l : LeftTrivial π C) :
    ∃ d : M, (∀ g : G, g • d = d) ∧ ∀ x y, π x ≠ 1 → π y ≠ 1 → C x y = d := by
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp card
  obtain ⟨t,rfl⟩ := sur s
  have eq (x y : G) (nx : π x ≠ 1) (ny : π y ≠ 1) : C x y = C t t :=
    (left_const h r l (two_same card nx ns) y).trans (right_const h r _ (two_same card ny ns))
  refine ⟨C t t,fun g => ?_,eq⟩
  have e := h g t t
  rw [r g (t*t) (by rw [map_mul,two_prod card ns ns]),mul_one] at e
  rw [← e]
  by_cases a : π g = 1
  · rw [l _ _ a,one_mul,eq _ _ (by rw [map_mul,a,one_mul]; exact ns) ns]
  rw [eq _ _ a ns,l (g*t) t (by rw [map_mul,two_prod card a ns]),mul_one]

theorem norm_split (card : Nat.card B = 2) (r : RightTrivial π C) (l : LeftTrivial π C)
    {d : M} (hd : ∀ x y, π x ≠ 1 → π y ≠ 1 → C x y = d) (u : M)
    (fixed : ∀ g, π g = 1 → g • u = u) (norm : ∀ g, π g ≠ 1 → u * g • u = d) :
    ∃ b : G → M, ∀ x y, C x y = delta b x y := by
  classical
  refine ⟨fun g => if π g = 1 then 1 else u,fun x y => ?_⟩
  unfold delta
  by_cases hy : π y = 1
  · simp [r _ _ hy,hy,map_mul]
  by_cases hx : π x = 1
  · simp [l _ _ hx,hx,hy,map_mul,fixed _ hx]
  simp [hd x y hx hy,hx,hy,map_mul,two_prod card hx hy,norm _ hx]

theorem stitch (b a : G → M) (e : ∀ x y, changeBy C b x y = delta a x y) :
    ∀ x y, C x y = delta (b*a) x y := by
  intro x y
  apply div_eq_one.mp
  change changeBy C (b*a) x y = 1
  rw [change_mul,changeBy,e,div_self']

end SawinTower.Factor
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

abbrev res (E F L : Type) [Field E] [Field F] [Field L]
    [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L] [IsGalois E F] :=
  AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)

def intoKer (E : Type) [Field E] [NumberField E] [Algebra E F] [Algebra E L] [IsScalarTower E F L]
    [IsGalois E F] [IsGalois E L] (x : Gal(L/F)) : (res E F L).ker :=
  ⟨x.restrictScalars E,(restrict_iff (F:=F) _).mpr (fun t => x.commutes t)⟩

theorem intoKer_surj : Function.Surjective (intoKer E (F:=F) (L:=L)) := by
  intro x
  let y : Gal(L/F) := { x.val.toRingEquiv with commutes' := (restrict_iff (F:=F) x.val).mp x.property }
  exact ⟨y,rfl⟩

theorem kernel90 : HilbertKernel (res E F L) Lˣ := by
  intro f hf
  let g : Gal(L/F) → Lˣ := fun x => f (intoKer E x)
  have hg : groupCohomology.IsMulCocycle₁ g := fun x y => hf (intoKer E x) (intoKer E y)
  obtain ⟨a,ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units g hg
  refine ⟨a,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := intoKer_surj x
  exact ha y

theorem kill_kernel {C : Gal(L/E) → Gal(L/E) → Lˣ} (h : Cycle C)
    (a : Gal(L/F) → Lˣ) (ha : ∀ x y : Gal(L/F), C (x.restrictScalars E) (y.restrictScalars E) = delta a x y) :
    ∃ b : Gal(L/E) → Lˣ, RightTrivial (res E F L) (changeBy C b) ∧
      LeftTrivial (res E F L) (changeBy C b) := by
  classical
  let f (x : Gal(L/E)) : Lˣ := if hx : res E F L x = 1 then
    a { x.toRingEquiv with commutes' := (restrict_iff (F:=F) x).mp hx } else 1
  have fe (x : Gal(L/F)) : f (x.restrictScalars E) = a x := by
    unfold f
    rw [dif_pos (show res E F L (x.restrictScalars E) = 1 from (intoKer E x).property)]
    rfl
  apply descended (AlgEquiv.restrictNormalHom_surjective L) kernel90 h f
  intro x y hx hy
  obtain ⟨u,hu⟩ := intoKer_surj (⟨x,hx⟩ : (res E F L).ker)
  obtain ⟨v,hv⟩ := intoKer_surj (⟨y,hy⟩ : (res E F L).ker)
  have xu : x = u.restrictScalars E := (congrArg Subtype.val hu).symm
  have yv : y = v.restrictScalars E := (congrArg Subtype.val hv).symm
  rw [xu,yv,ha,delta,delta,fe,fe,show u.restrictScalars E * v.restrictScalars E =
    (u*v).restrictScalars E from rfl,fe]
  rfl

end SawinTower.Factor

end
end

section
namespace SawinTower.Factor
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_above (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  exact top_unique (h.ge.trans Ideal.mul_le_left)

def NormStep : Prop :=
  ∀ (E F L : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsTotallyReal L]
    [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
    [IsGalois E F] [IsGalois E L] [IsGalois F L],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 L) = ⊤ →
    ∀ (C : Gal(L/E) → Gal(L/E) → Lˣ), (∀ x y, C x y ^ 2 = 1) →
    ∀ (b : Gal(L/E) → Lˣ) (d : Lˣ), (∀ g : Gal(L/E), g • d = d) →
    (∀ x y, res E F L y = 1 → changeBy C b x y = 1) →
    (∀ x y, res E F L x ≠ 1 → res E F L y ≠ 1 → changeBy C b x y = d) →
    ∃ u : Lˣ, (∀ g, res E F L g = 1 → g • u = u) ∧
      ∀ g, res E F L g ≠ 1 → u * g • u = d

def Splits (E L : Type) [Field E] [Field L] [Algebra E L] :=
  ∀ C : Gal(L/E) → Gal(L/E) → Lˣ, Cycle C → (∀ x y, C x y ^ 2 = 1) →
    ∃ b : Gal(L/E) → Lˣ, ∀ x y, C x y = delta b x y

theorem induction_step [IsTotallyReal E] [IsTotallyReal F] [IsTotallyReal L]
    [IsGalois E F] [IsGalois E L] [IsGalois F L] (norm : NormStep)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 L) = ⊤) (ih : Splits F L) :
    Splits E L := by
  intro C h s
  let f := AlgEquiv.restrictScalarsHom E (S:=F) (A:=L)
  let D (x y : Gal(L/F)) := C (f x) (f y)
  have hd : Cycle D := by
    intro x y z
    unfold D
    rw [map_mul,map_mul]
    exact h _ _ _
  obtain ⟨a,ha⟩ := ih D hd (fun x y => s _ _)
  obtain ⟨b,r,l⟩ := kill_kernel (F:=F) h a ha
  have size : Nat.card Gal(F/E) = 2 := (IsGalois.card_aut_eq_finrank E F).trans deg
  obtain ⟨d,fix,eq⟩ := parameter size (AlgEquiv.restrictNormalHom_surjective L) (change_cycle h b) r l
  obtain ⟨u,hu,nu⟩ := norm E F L deg ur C s b d fix r eq
  obtain ⟨v,hv⟩ := norm_split size r l eq u hu nu
  exact ⟨b*v,stitch b v hv⟩

theorem by_degree (norm : NormStep) (n : ℕ) :
    ∀ (E L : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field L] [NumberField L] [IsTotallyReal L] [Algebra E L] [IsGalois E L],
    Nat.card Gal(L/E) = 2^n → differentIdeal (𝓞 E) (𝓞 L) = ⊤ → Splits E L := by
  induction n with
  | zero =>
    intro E L _ _ _ _ _ _ _ _ size _ C h _
    rw [pow_zero] at size
    have sub := (Nat.card_eq_one_iff_unique.mp size).1
    refine ⟨fun _ => C 1 1,fun x y => ?_⟩
    rw [Subsingleton.elim x 1, Subsingleton.elim y 1,delta,one_smul,mul_div_cancel_right]
  | succ n ih =>
    intro E L _ _ _ _ _ _ _ _ size ur
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G:=Gal(L/E)) 2 (n:=n)
      (by rw [size,pow_succ]; exact dvd_mul_right _ _)
    have idx : H.index = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
      rw [H.index_mul_card,hH,size,pow_succ']
    let : H.Normal := Subgroup.normal_of_index_eq_two idx
    let J := IntermediateField.fixedField H
    let : NumberField J := NumberField.of_module_finite E J
    let : IsTotallyReal J := IsTotallyReal.of_algebra J L
    let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
    let : IsGalois J L := IsGalois.tower_top_of_isGalois E J L
    have rank : finrank J L = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have deg : finrank E J = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank J L from finrank_pos)
      rw [Module.finrank_mul_finrank,← IsGalois.card_aut_eq_finrank,rank,← idx,H.index_mul_card]
    exact induction_step norm deg ur (ih J L (by rw [IsGalois.card_aut_eq_finrank,rank,hH])
      (unramified_above ur))

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module SawinGS
open scoped NumberField

theorem sign_of_norm (norm : NormStep) : SignSplitting := by
  intro E F _ _ _ _ _ _ _ _ _ pg ur c hc
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp pg
  let s (x : K) : Fˣ := ⟨paritySign F x,paritySign F x,by rw [← sq,sign_square],by rw [← sq,sign_square]⟩
  let C (x y : Gal(F/E)) := s (c (x,y))
  have h : Cycle C := by
    intro x y z
    apply Units.ext
    change paritySign F (c (x,y)) * paritySign F (c (x*y,z)) =
      x (paritySign F (c (y,z))) * paritySign F (c (x,y*z))
    have e := (show ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0 from hc) x y z
    have char : ∀ a : K, a+a = 0 := by decide
    rw [show x (paritySign F (c (y,z))) = _ from sign_map x.toRingEquiv.toRingHom _,
      ← sign_sub,← sign_sub]
    congr 1
    linear_combination -e + char (c (x,y*z)) - char (c (x*y,z))
  have sqc (x y : Gal(F/E)) : C x y ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact sign_square _
  obtain ⟨b,hb⟩ := by_degree norm n E F hn ur C h sqc
  refine ⟨b,fun x y => ?_⟩
  exact congrArg Units.val (div_eq_iff_eq_mul.mp (hb x y).symm)

theorem from_norm_step (norm : NormStep) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_sign_splitting (sign_of_norm norm)

end SawinTower.Factor
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {F : Type} [Field F] [NumberField F]

theorem as_frac (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = x*(b:F) := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have n := nonZeroDivisors.ne_zero hb
  exact ⟨a,b,n,(div_eq_iff (show (b:F) ≠ 0 from fun h => n (Subtype.ext h))).mp e⟩

def num (x : F) := (as_frac x).choose
def den (x : F) := (as_frac x).choose_spec.choose

def orderAt (Q : Ideal (𝓞 F)) (x : F) : ℤ :=
  (ordI Q (Ideal.span {num x}) : ℤ) - ordI Q (Ideal.span {den x})

theorem den_ne (x : F) : den x ≠ 0 := (as_frac x).choose_spec.choose_spec.1
theorem num_eq (x : F) : (num x:F) = x*(den x:F) := (as_frac x).choose_spec.choose_spec.2
theorem num_ne {x : F} (n : x ≠ 0) : num x ≠ 0 := by
  intro h
  have e := num_eq x
  rw [h] at e
  exact mul_ne_zero n (fun h => den_ne x (Subtype.ext h)) e.symm

theorem ord_mul_elem (Q : Ideal (𝓞 F)) {a b : 𝓞 F} (na : a ≠ 0) (nb : b ≠ 0) :
    ordI Q (Ideal.span {a*b}) = ordI Q (Ideal.span {a}) + ordI Q (Ideal.span {b}) := by
  rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz na) (span_nz nb)]

theorem order_frac (Q : Ideal (𝓞 F)) {x : F} (nx : x ≠ 0) {a b : 𝓞 F} (nb : b ≠ 0)
    (e : (a:F) = x*(b:F)) :
    orderAt Q x = (ordI Q (Ideal.span {a}) : ℤ) - ordI Q (Ideal.span {b}) := by
  have na : a ≠ 0 := by
    intro h
    rw [h] at e
    exact mul_ne_zero nx (fun q => nb (Subtype.ext q)) e.symm
  have eq : num x * b = a * den x := by
    apply Subtype.ext
    change (num x:F)*(b:F) = (a:F)*(den x:F)
    rw [e,num_eq]; ring
  have c := congrArg (fun z => ordI Q (Ideal.span {z})) eq
  rw [ord_mul_elem Q (num_ne nx) nb,ord_mul_elem Q na (den_ne x)] at c
  unfold orderAt
  omega

theorem order_mul (Q : Ideal (𝓞 F)) {x y : F} (nx : x ≠ 0) (ny : y ≠ 0) :
    orderAt Q (x*y) = orderAt Q x + orderAt Q y := by
  have h : ((num x*num y:𝓞 F):F) = x*y*((den x*den y:𝓞 F):F) := by
    change (num x:F)*(num y:F) = x*y*((den x:F)*(den y:F))
    rw [num_eq,num_eq]; ring
  rw [order_frac Q (mul_ne_zero nx ny) (mul_ne_zero (den_ne x) (den_ne y)) h,
    ord_mul_elem _ (num_ne nx) (num_ne ny),ord_mul_elem _ (den_ne x) (den_ne y)]
  unfold orderAt
  omega

theorem order_unit (Q : Ideal (𝓞 F)) {x : F} (h : x^2 = 1) : orderAt Q x = 0 := by
  have nx : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have a := order_mul Q nx nx
  rw [← sq,h] at a
  have b := order_mul Q (one_ne_zero (α:=F)) one_ne_zero
  rw [one_mul] at b
  omega

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem ord_pow (Q I : Ideal (𝓞 F)) (n : ℕ) : ordI Q (I^n) = n*ordI Q I := by
  unfold ordI
  rw [normalizedFactors_pow,Multiset.count_nsmul]

theorem ord_mapped (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {Q : Ideal (𝓞 F)} (pr : Prime Q) {p : Ideal (𝓞 E)} [Q.LiesOver p]
    {I : Ideal (𝓞 E)} (ni : I ≠ 0) :
    ordI Q (I.map (algebraMap (𝓞 E) (𝓞 F))) = ordI p I := by
  classical
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  have np : p ≠ 0 := by rw [Ideal.over_def Q p]; exact Ideal.under_ne_bot _ pr.ne_zero
  have pp : p.IsPrime := by rw [Ideal.over_def Q p]; infer_instance
  have hp := Ideal.prime_of_isPrime np pp
  let f := algebraMap (𝓞 E) (𝓞 F)
  obtain ⟨A,h,n⟩ := away_factor hp ni
  have na : A ≠ 0 := by intro ha; apply ni; rw [h,ha,mul_zero]
  have z : ordI Q (A.map f) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro mem
    apply n
    rw [Ideal.over_def Q p]
    exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors mem))
  have one : ordI Q (p.map f) = 1 := by
    rw [ordI_map_prime ur pr hp,if_pos (Ideal.over_def Q p).symm]
  calc
    _ = ordI Q ((p^ordI p I*A).map f) := congrArg (fun J : Ideal (𝓞 E) => ordI Q (J.map f)) h
    _ = _ := by
      rw [Ideal.map_mul,Ideal.map_pow,ordI_mul _ (pow_ne_zero _ (Ideal.map_ne_bot_of_ne_bot np))
        (Ideal.map_ne_bot_of_ne_bot na),ord_pow,z,one,mul_one,add_zero]

theorem order_base (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {Q : Ideal (𝓞 F)} (pr : Prime Q) {p : Ideal (𝓞 E)} [Q.LiesOver p]
    {x : E} (nx : x ≠ 0) :
    orderAt Q (algebraMap E F x) = orderAt p x := by
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nb : f (den x) ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr (den_ne _)
  have e : (f (num x):F) = algebraMap E F x * (f (den x):F) := by
    change algebraMap E F (num x:E) = algebraMap E F x * algebraMap E F (den x:E)
    rw [num_eq,map_mul]
  have eq {a : 𝓞 E} (na : a ≠ 0) : ordI Q (Ideal.span {f a}) = ordI p (Ideal.span {a}) := by
    rw [← Set.image_singleton,← Ideal.map_span]
    exact ord_mapped ur pr (span_nz na)
  rw [order_frac Q ((map_ne_zero_iff _ (algebraMap E F).injective).mpr nx) nb e,eq (num_ne nx),eq (den_ne x)]
  rfl

theorem order_conj {P Q : Ideal (𝓞 F)} (pr : Prime P) (qr : Prime Q) (σ : Gal(F/E))
    (hσ : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
          σ • P = Q) {x : F} (nx : x ≠ 0) : orderAt Q (σ x) = orderAt P x := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  change σ • P = Q at hσ
  have e {a : 𝓞 F} (na : a ≠ 0) : ordI Q (Ideal.span {σ • a}) = ordI P (Ideal.span {a}) := by
    have ns := (smul_ne_zero_iff_ne σ).mpr na
    rw [ordI_mult pr (span_nz na),ordI_mult qr (span_nz ns),← hσ]
    have hs : Ideal.span {σ • a} = σ • Ideal.span {a} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [hs]
    exact multiplicity_map_eq (MulSemiringAction.toRingAut Gal(F/E) (Ideal (𝓞 F)) σ)
  have co (a : 𝓞 F) : ((σ • a : 𝓞 F):F) = σ (a:F) := algebraMap_galRestrict_apply (𝓞 E) σ a
  have d : ((σ • num x : 𝓞 F):F) = σ x * ((σ • den x : 𝓞 F):F) := by rw [co,co,num_eq,map_mul]
  rw [order_frac Q ((map_ne_zero_iff _ σ.injective).mpr nx) ((smul_ne_zero_iff_ne σ).mpr (den_ne x)) d,
    e (num_ne nx),e (den_ne x)]
  rfl

end SawinTower.Factor

end
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L] [IsGalois F L]

theorem inert_lift (card : Nat.card Gal(F/E) = 2) {p : Ideal (𝓞 E)} (pp : Prime p)
    (unique : Subsingleton (p.primesOver (𝓞 F))) {Q : Ideal (𝓞 L)}
    (pr : Prime Q) [Q.LiesOver p] :
    ∃ g : Gal(L/E), res E F L g ≠ 1 ∧ ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x := by
  classical
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp card
  obtain ⟨g,hg⟩ := (show Function.Surjective (res E F L) from AlgEquiv.restrictNormalHom_surjective L) s
  let : MulSemiringAction Gal(L/E) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 E) E L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/E) (𝓞 E) (𝓞 L) E L
  let R := g • Q
  have qr : Prime R := (MulEquiv.prime_iff (MulSemiringAction.toRingAut Gal(L/E) (Ideal (𝓞 L)) g)).mpr pr
  let : R.IsPrime := Ideal.isPrime_of_prime qr
  let : R.LiesOver p := by
    apply (Ideal.liesOver_iff _ _).mpr
    ext x
    have e : g • algebraMap (𝓞 E) (𝓞 L) x = algebraMap (𝓞 E) (𝓞 L) x :=
      Subtype.ext ((algebraMap_galRestrict_apply (𝓞 E) g
        (algebraMap (𝓞 E) (𝓞 L) x)).trans (g.commutes (x:E)))
    rw [Ideal.mem_of_liesOver Q p]
    change algebraMap (𝓞 E) (𝓞 L) x ∈ Q ↔ algebraMap (𝓞 E) (𝓞 L) x ∈ g • Q
    exact (Ideal.smul_mem_pointwise_smul_iff (a:=g) (S:=Q) (x:=algebraMap (𝓞 E) (𝓞 L) x)).symm.trans
      (by rw [e])
  let P := Q.under (𝓞 F)
  let T := R.under (𝓞 F)
  let : P.LiesOver p := Ideal.LiesOver.tower_bot Q P p
  let : T.LiesOver p := Ideal.LiesOver.tower_bot R T p
  have e : P = T := congrArg Subtype.val (unique.elim
    (⟨P,inferInstance,inferInstance⟩ : p.primesOver (𝓞 F)) ⟨T,inferInstance,inferInstance⟩)
  let : R.LiesOver P := ⟨e⟩
  let : MulSemiringAction Gal(L/F) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/F) (𝓞 F) (𝓞 L) F L
  obtain ⟨h,hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P R Q Gal(L/F)
  refine ⟨h.restrictScalars E * g,?_,fun x nx => ?_⟩
  · rw [map_mul,show res E F L (h.restrictScalars E) = 1 from (intoKer E h).property,one_mul,hg]
    exact ns
  exact (order_conj qr pr h hh ((map_ne_zero_iff _ g.injective).mpr nx)).trans
    (order_conj pr qr g rfl nx)

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L] [IsGalois F L]

theorem order_relation (Q : Ideal (𝓞 L)) (C : Gal(L/E) → Gal(L/E) → Lˣ)
    (sign : ∀ x y, C x y ^ 2 = 1) (b : Gal(L/E) → Lˣ)
    {g : Gal(L/E)} (stable : ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x)
    (k : Gal(L/E)) {d : Lˣ} (eq : changeBy C b g k = d) :
    orderAt Q (b (g*k):L) = orderAt Q (d:L) + orderAt Q (b g:L) + orderAt Q (b k:L) := by
  have z : orderAt Q (C g k:L) = 0 := order_unit Q (by
    rw [← Units.val_pow_eq_pow_val,sign]; rfl)
  have e := div_eq_iff_eq_mul.mp eq
  change C g k = d * (b g * (g • b k) / b (g*k)) at e
  rw [← mul_div_assoc,eq_div_iff_mul_eq'] at e
  have f : (C g k:L)*(b (g*k):L) = (d:L)*((b g:L)*g (b k:L)) := congrArg Units.val e
  have h := congrArg (orderAt Q) f
  have n := (map_ne_zero_iff _ g.injective).mpr (b k).ne_zero
  rw [order_mul Q (C g k).ne_zero (b _).ne_zero,
    order_mul Q d.ne_zero (mul_ne_zero (b g).ne_zero n),order_mul Q (b g).ne_zero n,
    stable _ (b k).ne_zero,z,zero_add,← add_assoc] at h
  exact h

theorem kernel_order (Q : Ideal (𝓞 L)) (C : Gal(L/E) → Gal(L/E) → Lˣ)
    (sign : ∀ x y, C x y ^ 2 = 1) (b : Gal(L/E) → Lˣ)
    (r : RightTrivial (res E F L) (changeBy C b))
    {g : Gal(L/E)} (stable : ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x)
    (hg : res E F L g = 1) : orderAt Q (b g:L) = 0 := by
  have z : orderAt Q ((1:Lˣ):L) = 0 := order_unit Q (by simp)
  have e (n : ℕ) : orderAt Q (b (g^n):L) = n * orderAt Q (b g:L) + orderAt Q (b 1:L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',order_relation Q C sign b stable _ (r g (g^n) (by rw [map_pow,hg,one_pow])),z,ih]
      push_cast
      ring
  have h := e (Nat.card Gal(L/E))
  rw [pow_card_eq_one'] at h
  have pos : 0 < Nat.card Gal(L/E) := Nat.card_pos
  exact (mul_eq_zero.mp (show (Nat.card Gal(L/E):ℤ)*orderAt Q (b g:L) = 0 by omega)).resolve_left (by omega)

theorem inert_even (card : Nat.card Gal(F/E) = 2) (ur : differentIdeal (𝓞 E) (𝓞 L) = ⊤)
    (C : Gal(L/E) → Gal(L/E) → Lˣ) (sign : ∀ x y, C x y ^ 2 = 1)
    (b : Gal(L/E) → Lˣ) (d : Lˣ)
    (r : RightTrivial (res E F L) (changeBy C b))
    (hd : ∀ x y, res E F L x ≠ 1 → res E F L y ≠ 1 → changeBy C b x y = d)
    {a : E} (na : a ≠ 0) (ea : algebraMap E L a = (d:L))
    {p : Ideal (𝓞 E)} (pp : Prime p) (unique : Subsingleton (p.primesOver (𝓞 F))) :
    Even (orderAt p a) := by
  let : p.IsPrime := Ideal.isPrime_of_prime pp
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S:=𝓞 L) p
  have pr := Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver pp.ne_zero Q.property)
    (inferInstance : Q.val.IsPrime)
  obtain ⟨g,ng,sg⟩ := inert_lift (L:=L) card pp unique pr
  have st (x : L) (nx : x ≠ 0) : orderAt Q.val ((g*g) x) = orderAt Q.val x :=
    (sg _ ((map_ne_zero_iff _ g.injective).mpr nx)).trans (sg x nx)
  have z := kernel_order Q.val C sign b r st (by rw [map_mul,two_prod card ng ng])
  have h := order_relation Q.val C sign b sg g (hd g g ng ng)
  have e := order_base ur pr (p:=p) na
  rw [ea] at e
  exact ⟨-orderAt Q.val (b g:L),by omega⟩

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField

def QuadraticNorm : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ a : E, a ≠ 0 →
    (∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) → Even (orderAt p a)) →
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F a

theorem norm_step (hn : QuadraticNorm) : NormStep := by
  intro E F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deg ur C sign b d fix r hd
  have size : Nat.card Gal(F/E) = 2 := (IsGalois.card_aut_eq_finrank E F).trans deg
  have fixed : ∀ g : Gal(L/E), g (d:L) = (d:L) := fun g => congrArg Units.val (fix g)
  obtain ⟨a,ea⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) _).mpr fixed
  have na : a ≠ 0 := by intro h; rw [h,map_zero] at ea; exact d.ne_zero ea.symm
  obtain ⟨v,hv⟩ := hn E F deg (unramified_below ur) a na
    (fun _ p u => inert_even size ur C sign b d r hd na ea p u)
  have eq (g : Gal(L/E)) (ng : res E F L g ≠ 1) :
      algebraMap F L v * g (algebraMap F L v) = (d:L) := by
    rw [← AlgEquiv.restrictNormal_commutes g F,← map_mul]
    change algebraMap F L (v * res E F L g v) = _
    rw [hv _ ng,← IsScalarTower.algebraMap_apply,ea]
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp size
  obtain ⟨g,rfl⟩ := (show Function.Surjective (res E F L) from AlgEquiv.restrictNormalHom_surjective L) s
  have nv : algebraMap F L v ≠ 0 := by
    intro h
    have e := eq g ns
    rw [h,zero_mul] at e
    exact d.ne_zero e.symm
  exact ⟨Units.mk0 _ nv,fun x hx => Units.ext ((restrict_iff (F:=F) x).mp hx v),
    fun x hx => Units.ext (eq x hx)⟩

theorem from_quadratic_norm (hn : QuadraticNorm) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_norm_step (norm_step hn)

end SawinTower.Factor
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem split_degree (deg : finrank E F = 2)
    {p : Ideal (𝓞 E)} [p.IsPrime] (P : p.primesOver (𝓞 F))
    (many : ¬Subsingleton (p.primesOver (𝓞 F))) : P.val.inertiaDeg (𝓞 E) = 1 := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let : Nontrivial (p.primesOver (𝓞 F)) := not_subsingleton_iff_nontrivial.mp many
  have big : 1 < (p.primesOver (𝓞 F)).ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 F) Gal(F/E)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p P.val Gal(F/E),
    Ideal.ramificationIdxIn_eq_ramificationIdx p P.val Gal(F/E),IsGalois.card_aut_eq_finrank,deg] at h
  have a := Ideal.inertiaDeg_pos P.val (𝓞 E)
  have b := Ideal.ramificationIdx_pos P.val (𝓞 E)
  have le := Nat.le_mul_of_pos_left (P.val.inertiaDeg (𝓞 E)) b
  nlinarith

theorem norm_prime_power (deg : finrank E F = 2) {p : Ideal (𝓞 E)} (pp : Prime p)
    (k : ℕ) (h : Subsingleton (p.primesOver (𝓞 F)) → Even k) :
    ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = p^k := by
  let : p.IsPrime := Ideal.isPrime_of_prime pp
  let : p.IsMaximal := (Ideal.isPrime_of_prime pp).isMaximal pp.ne_zero
  by_cases unique : Subsingleton (p.primesOver (𝓞 F))
  · obtain ⟨m,hm⟩ := h unique
    refine ⟨(p.map (algebraMap (𝓞 E) (𝓞 F)))^m,?_⟩
    rw [map_pow,Ideal.relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg,
      ← pow_mul,two_mul,hm]
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p
  let : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val p
  exact ⟨P.val^k,by rw [map_pow,Ideal.relNorm_eq_pow_of_isMaximal P.val p,split_degree deg P unique,pow_one]⟩

theorem ideal_preimage (deg : finrank E F = 2) {I : Ideal (𝓞 E)} (ni : I ≠ 0)
    (h : ∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) →
      Even (multiplicity p I)) :
    ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = I := by
  classical
  let S := (normalizedFactors I).toFinset
  have choose (p : Ideal (𝓞 E)) (hp : p ∈ S) :
      ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = p^ordI p I := by
    have pr := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    exact norm_prime_power deg pr _ (by rw [ordI_mult pr ni]; exact h p pr)
  choose! J hJ using choose
  refine ⟨∏ p ∈ S, J p,?_⟩
  rw [map_prod]
  exact (Finset.prod_congr rfl hJ).trans ((Finset.prod_multiset_count (normalizedFactors I)).symm.trans
    (Ideal.prod_normalizedFactors_eq_self ni))

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem pair_norm (deg : finrank E F = 2) (v : F) {τ : Gal(F/E)} (ne : τ ≠ 1) :
    v * τ v = algebraMap E F (Algebra.norm E v) := by
  classical
  have size := (IsGalois.card_aut_eq_finrank E F).trans deg
  have e : (Finset.univ : Finset Gal(F/E)) = {1,τ} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact or_iff_not_imp_left.mpr (fun h => two_same size h ne)
  rw [Algebra.norm_eq_prod_automorphisms,e,Finset.prod_pair (Ne.symm ne)]
  rfl

theorem norm_as_field (E : Type) [Field E] [NumberField E] [Algebra E F] (x : 𝓞 F) :
    (Algebra.intNorm (𝓞 E) (𝓞 F) x:E) = Algebra.norm E (x:F) :=
  Algebra.algebraMap_intNorm (L:=F) (K:=E) x

theorem norm_ratio {a : 𝓞 E} {I J K : (Ideal (𝓞 F))⁰}
    (ha : Ideal.relNorm (𝓞 E) I.val = Ideal.span {a})
    (eq : ClassGroup.mk0 (I*J) = ClassGroup.mk0 K)
    (e : Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val) :
    ∃ (z : F) (u : (𝓞 E)ˣ), Algebra.norm E z * (u:E) = (a:E) := by
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp eq
  change Ideal.span {x} * (I.val * J.val) = Ideal.span {y} * K.val at h
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,ha,e,← mul_assoc] at t
  have nk : Ideal.relNorm (𝓞 E) K.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero K.property)
  have r := mul_right_cancel₀ nk t
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_span_singleton] at r
  obtain ⟨u,hu⟩ := r.symm
  have f : Algebra.norm E (y:F) * (u:E) = Algebra.norm E (x:F) * (a:E) := by
    rw [← norm_as_field,← norm_as_field]
    exact congrArg Subtype.val hu
  have ne : Algebra.norm E (x:F) ≠ 0 := mt (Algebra.norm_eq_zero_iff.mp) (fun h => nx (Subtype.ext h))
  refine ⟨(y:F)/(x:F),u,?_⟩
  have ef : Algebra.norm E ((y:F)/(x:F)) = Algebra.norm E (y:F) / Algebra.norm E (x:F) := by
    apply (eq_div_iff ne).mpr
    rw [← map_mul,div_mul_cancel₀ _ (show (x:F) ≠ 0 from fun h => nx (Subtype.ext h))]
  rw [ef,div_mul_eq_mul_div,f,mul_div_cancel_left₀ _ ne]

theorem norm_of_ideal_kernel (deg : finrank E F = 2)
    (units : ∀ u : (𝓞 E)ˣ, ∃ v : F, Algebra.norm E v = (u:E))
    (kernel : ∀ I : (Ideal (𝓞 F))⁰, (Ideal.relNorm (𝓞 E) I.val).IsPrincipal →
      ∃ J K : (Ideal (𝓞 F))⁰, ClassGroup.mk0 (I*J) = ClassGroup.mk0 K ∧
        Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val)
    {a : 𝓞 E} (na : a ≠ 0) (par : ∀ p : Ideal (𝓞 E), Prime p →
       Subsingleton (p.primesOver (𝓞 F)) → Even (multiplicity p (Ideal.span {a}))) :
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F (a:E) := by
  obtain ⟨I,h⟩ := ideal_preimage deg (span_nz na) par
  have ni : I ≠ 0 := by intro e; apply span_nz na; rw [← h,e,map_zero]
  let A : (Ideal (𝓞 F))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero ni⟩
  obtain ⟨J,K,eq,e⟩ := kernel A ⟨⟨a,h⟩⟩
  obtain ⟨z,u,t⟩ := norm_ratio (I:=A) h eq e
  obtain ⟨v,hv⟩ := units u
  exact ⟨z*v,fun τ n => by rw [pair_norm deg _ n,map_mul,hv,t]⟩

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
abbrev Cl (E : Type) [Field E] [NumberField E] := ClassGroup (𝓞 E)
abbrev NI (E : Type) [Field E] [NumberField E] := ↥(Ideal (𝓞 E))⁰

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem class_lift {A : Type} [CommGroup A] (f : NI F → A)
    (mult : ∀ I J, f (I*J) = f I * f J)
    (resp : ∀ I J, ClassGroup.mk0 I = ClassGroup.mk0 J → f I = f J) :
    ∃ g : Cl F →* A, ∀ I, g (ClassGroup.mk0 I) = f I := by
  choose t ht using fun c : Cl F => ClassGroup.mk0_surjective c
  have h (I : NI F) : f (t (ClassGroup.mk0 I)) = f I := resp _ _ (ht _)
  have m (x y : Cl F) : f (t (x*y)) = f (t x) * f (t y) := by
    rw [← mult]
    exact resp _ _ (by rw [ht,map_mul,ht,ht])
  exact ⟨⟨⟨fun x => f (t x),by
    have e := m 1 1
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)⟩,m⟩,h⟩

def normI (E : Type) [Field E] [NumberField E] [Algebra E F] (I : NI F) : NI E :=
  ⟨Ideal.relNorm (𝓞 E) I.val,mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero I.property))⟩

theorem normC_exists (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] :
    ∃ g : Cl F →* Cl E, ∀ I, g (ClassGroup.mk0 I) = ClassGroup.mk0 (normI E I) := by
  apply class_lift
  · intro I J
    rw [← map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext (map_mul (Ideal.relNorm (𝓞 E)) I.val J.val))
  intro I J e
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp e
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  have ne {z : 𝓞 F} (nz : z ≠ 0) : Algebra.intNorm (𝓞 E) (𝓞 F) z ≠ 0 := by
    intro hz
    have t := norm_as_field E z
    rw [hz] at t
    exact nz (Subtype.ext (Algebra.norm_eq_zero_iff.mp t.symm))
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton] at t
  exact ⟨_,_,ne nx,ne ny,t⟩

def normC (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] :=
  (normC_exists E F).choose

theorem normC_mk (I : NI F) : normC E F (ClassGroup.mk0 I) = ClassGroup.mk0 (normI E I) :=
  (normC_exists E F).choose_spec I

section Action
variable {G : Type} [Group G] [MulSemiringAction G (𝓞 F)]

def conjugateI (g : G) (I : NI F) : NI F :=
  ⟨g • I.val,mem_nonZeroDivisors_of_ne_zero ((smul_ne_zero_iff_ne g).mpr (nonZeroDivisors.ne_zero I.property))⟩

theorem conjugateC_exists (g : G) :
    ∃ f : Cl F →* Cl F, ∀ I, f (ClassGroup.mk0 I) = ClassGroup.mk0 (conjugateI g I) := by
  apply class_lift
  · intro I J
    rw [← map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext (smul_mul' g I.val J.val))
  intro I J e
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp e
  have eq (z : 𝓞 F) : g • Ideal.span {z} = Ideal.span {g • z} := by
    rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
  have t := congrArg (fun A : Ideal (𝓞 F) => g • A) h
  rw [smul_mul',smul_mul',eq,eq] at t
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨_,_,(smul_ne_zero_iff_ne g).mpr nx,(smul_ne_zero_iff_ne g).mpr ny,t⟩

def conjugateC (F : Type) [Field F] [NumberField F] [MulSemiringAction G (𝓞 F)] (g : G) :=
  (conjugateC_exists (F:=F) g).choose

theorem conjugateC_mk (g : G) (I : NI F) :
    conjugateC F g (ClassGroup.mk0 I) = ClassGroup.mk0 (conjugateI g I) :=
  (conjugateC_exists g).choose_spec I

end Action

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors

section FiniteComparison
variable {B C : Type} [CommGroup B] [CommGroup C] [Finite B] [Finite C]

def difference (s : B →* B) := s / MonoidHom.id B

theorem card_map (f : B →* C) : Nat.card B = Nat.card f.range * Nat.card f.ker := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at h

theorem ambiguous_compare (N : B →* C) (s : B →* B) (stable : ∀ x, N (s x) = N x)
    (lower : Nat.card C ≤ 2 * Nat.card N.range)
    {v u : ℕ} (vu : v ≤ u) (pos : 0 < u)
    (upper : 2 * Nat.card (difference s).ker * u ≤ Nat.card C * v) :
    (difference s).range = N.ker ∧ v = u := by
  have le : (difference s).range ≤ N.ker := by
    rintro _ ⟨x,rfl⟩
    change N (s x / x) = 1
    rw [map_div,stable,div_self']
  have n := card_map N
  have d := card_map (difference s)
  have bnd : Nat.card N.range ≤ Nat.card (difference s).ker := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card N.ker from Nat.card_pos)
    rw [← n,d,mul_comm]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le le)
  have a : 2 * Nat.card (difference s).ker ≤ Nat.card C :=
    Nat.le_of_mul_le_mul_right (upper.trans (Nat.mul_le_mul_left _ vu)) pos
  have e := le_antisymm (Nat.le_of_mul_le_mul_left (a.trans lower) (by decide : 0 < 2)) bnd
  have eq := n.symm.trans d
  rw [e,mul_comm] at eq
  refine ⟨Subgroup.eq_of_le_of_card_ge le (Nat.eq_of_mul_eq_mul_right Nat.card_pos eq).le,le_antisymm vu ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card C from Nat.card_pos)
  exact (Nat.mul_le_mul_right u (lower.trans (Nat.mul_le_mul_left _ bnd))).trans upper

end FiniteComparison

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    {G : Type} [Group G] [MulSemiringAction G (𝓞 F)] [SMulCommClass G (𝓞 E) (𝓞 F)]

theorem stable_normC (s : G) (x : Cl F) : normC E F (conjugateC F s x) = normC E F x := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  rw [conjugateC_mk,normC_mk,normC_mk]
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.relNorm_smul (𝓞 E) s I.val))

theorem kernel_from_range (s : G) (eq : (difference (conjugateC F s)).range = (normC E F).ker)
    (I : NI F) (p : (Ideal.relNorm (𝓞 E) I.val).IsPrincipal) :
    ∃ J K : NI F, ClassGroup.mk0 (I*J) = ClassGroup.mk0 K ∧
      Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val := by
  have mem : ClassGroup.mk0 I ∈ (difference (conjugateC F s)).range := by
    rw [eq,MonoidHom.mem_ker,normC_mk]
    exact (ClassGroup.mk0_eq_one_iff (normI E I).property).mpr p
  obtain ⟨x,hx⟩ := mem
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective x
  refine ⟨J,conjugateI s J,?_,(Ideal.relNorm_smul (𝓞 E) s J.val).symm⟩
  change conjugateC F s (ClassGroup.mk0 J) / ClassGroup.mk0 J = ClassGroup.mk0 I at hx
  rw [map_mul,← conjugateC_mk]
  exact (div_eq_iff_eq_mul.mp hx).symm

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField NumberField.Units NumberField.InfinitePlace Module
open scoped NumberField
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem torsion_sign (x : torsion E) : (x : (𝓞 E)ˣ) = 1 ∨ (x : (𝓞 E)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 E)ˣ)
  · erw [← orderOf_units, ← orderOf_submonoid] at hc
    have eq := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : E))
    have h := card_add_two_mul_card_eq_rank E
    rw [eq,IsTotallyReal.nrComplexPlaces_eq_zero] at h
    have pos : 0 < finrank ℚ E := finrank_pos
    omega
  · interval_cases hi : orderOf (x : (𝓞 E)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem unit_cover (u : (𝓞 E)ˣ) :
    ∃ (i : UnitIndex E) (w : (𝓞 E)ˣ), u = unitRep E i * w^2 := by
  classical
  obtain ⟨⟨ζ,f⟩,hu,_⟩ := exist_unique_eq_mul_prod E u
  obtain ⟨s,hs⟩ : ∃ s : Bool, ζ.val = signUnit E s := by
    rcases torsion_sign E ζ with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  let b (j : Fin (NumberField.Units.rank E)) : Bool := decide (f j % 2 = 1)
  refine ⟨(s,b),∏ j, fundSystem E j ^ (f j / 2),?_⟩
  rw [hu,hs,unitRep,← Finset.prod_pow, mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (fundSystem E j) ^ (f j) = (fundSystem E j) ^ (b j).toInt * ((fundSystem E j) ^ (f j / 2))^2
  rw [sq,← zpow_add,← zpow_add]
  congr 1
  unfold b
  by_cases h : f j % 2 = 1 <;> simp [h] <;> omega

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors

variable (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [Algebra E F]

abbrev GoodUnits := {i : UnitIndex E // ∃ v : F, Algebra.norm E v = (unitRep E i:E)}

theorem exhaust_units (deg : finrank E F = 2)
    (eq : Nat.card (GoodUnits E F) = Nat.card (UnitIndex E)) :
    ∀ u : (𝓞 E)ˣ, ∃ v : F, Algebra.norm E v = (u:E) := by
  have onto := ((Nat.bijective_iff_injective_and_card (Subtype.val : GoodUnits E F → UnitIndex E)).mpr
    ⟨Subtype.val_injective,eq⟩).2
  intro u
  obtain ⟨i,w,rfl⟩ := unit_cover E u
  obtain ⟨⟨i,hi⟩,rfl⟩ := onto i
  obtain ⟨v,hv⟩ := hi
  refine ⟨v * algebraMap E F (w:E),?_⟩
  rw [map_mul,hv,Algebra.norm_algebraMap,deg]
  simp

variable [IsGalois E F]

def UpperBound : Prop :=
  letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  ∀ σ : Gal(F/E), σ ≠ 1 →
    2 * Nat.card (difference (conjugateC F σ)).ker * 2^finrank ℚ E ≤
      Nat.card (Cl E) * Nat.card (GoodUnits E F)

def LowerBound : Prop := Nat.card (Cl E) ≤ 2 * Nat.card (normC E F).range

theorem integral_from_bounds (deg : finrank E F = 2) (lo : LowerBound E F) (hi : UpperBound E F)
    {a : 𝓞 E} (na : a ≠ 0) (par : ∀ p : Ideal (𝓞 E), Prime p →
       Subsingleton (p.primesOver (𝓞 F)) → Even (multiplicity p (Ideal.span {a}))) :
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F (a:E) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp ((IsGalois.card_aut_eq_finrank E F).trans deg)
  have le := Nat.card_le_card_of_injective (Subtype.val : GoodUnits E F → UnitIndex E) Subtype.val_injective
  have h := hi σ ns
  rw [← unit_index_size E] at h
  obtain ⟨ker,units⟩ := ambiguous_compare (normC E F) (conjugateC F σ) (stable_normC σ)
    lo le Nat.card_pos h
  exact norm_of_ideal_kernel deg (exhaust_units E F deg units) (kernel_from_range σ ker) na par

end SawinTower.Factor

end
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField

def ClassBounds : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ → LowerBound E F ∧ UpperBound E F

theorem norm_from_bounds (bounds : ClassBounds) : QuadraticNorm := by
  intro E F _ _ _ _ _ _ _ _ deg ur a na par
  obtain ⟨lo,hi⟩ := bounds E F deg ur
  have nn := num_ne na
  have nd := den_ne a
  have paux : ∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) →
        Even (multiplicity p (Ideal.span {num a * den a})) := by
    intro p pp unique
    have h := par p pp unique
    unfold orderAt at h
    rw [← ordI_mult pp (span_nz (mul_ne_zero nn nd)),ord_mul_elem p nn nd]
    rw [Int.even_iff] at h
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨v,hv⟩ := integral_from_bounds E F deg lo hi (mul_ne_zero nn nd) paux
  have dne : algebraMap E F (den a:E) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun e => nd (Subtype.ext e))
  refine ⟨v / algebraMap E F (den a:E),fun τ ne => ?_⟩
  rw [map_div₀,τ.commutes,div_mul_div_comm,hv τ ne]
  change algebraMap E F ((num a:E)*(den a:E)) / _ = _
  rw [num_eq,map_mul,map_mul,mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero dne dne)]

theorem from_class_bounds (bounds : ClassBounds) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_quadratic_norm (norm_from_bounds bounds)

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem norm_product (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {I : Ideal (𝓞 F)} (ni : I ≠ 0) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    (Ideal.relNorm (𝓞 E) I).map (algebraMap (𝓞 E) (𝓞 F)) = I * (σ • I) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let f := algebraMap (𝓞 E) (𝓞 F)
  have le : (Ideal.relNorm (𝓞 E) I).map f ≤ I * (σ • I) := by
    rw [Ideal.map_relNorm,Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have e : f (Algebra.intNorm (𝓞 E) (𝓞 F) x) = x * (σ • x) := by
      apply Subtype.ext
      change algebraMap E F (Algebra.intNorm (𝓞 E) (𝓞 F) x:E) = (x:F) * ((σ • x : 𝓞 F):F)
      rw [norm_as_field,show ((σ • x : 𝓞 F):F) = σ (x:F) from algebraMap_galRestrict_apply (𝓞 E) σ x,pair_norm deg _ ns]
    rw [Function.comp_apply,e]
    exact Ideal.mul_mem_mul hx (Ideal.smul_mem_pointwise_smul σ x I hx)
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr le
  have t := congrArg (Ideal.relNorm (𝓞 E)) hK
  unfold f at t
  rw [Ideal.relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg,sq,
    map_mul,map_mul,Ideal.relNorm_smul] at t
  have nn : Ideal.relNorm (𝓞 E) I ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp ni
  have h : Ideal.relNorm (𝓞 E) K = 1 :=
    mul_left_cancel₀ (mul_ne_zero nn nn) (t.symm.trans (mul_one _).symm)
  have eq : K = ⊤ := Ideal.absNorm_eq_one_iff.mp (by rw [← Ideal.absNorm_relNorm (𝓞 E),h,map_one])
  change (Ideal.relNorm (𝓞 E) I).map f = _
  rw [hK,eq,← Ideal.one_eq_top,mul_one]

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem square_descend (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {J : Ideal (𝓞 E)} (nj : J ≠ 0) {I : Ideal (𝓞 F)}
    (h : J.map (algebraMap (𝓞 E) (𝓞 F)) = I^2) :
    ∃ A : Ideal (𝓞 E), J = A^2 ∧ A.map (algebraMap (𝓞 E) (𝓞 F)) = I := by
  classical
  have even (p : Ideal (𝓞 E)) (hp : p ∈ normalizedFactors J) : 2 ∣ ordI p J := by
    have pp := prime_of_normalized_factor p hp
    let : p.IsPrime := Ideal.isPrime_of_prime pp
    obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p
    have pr := Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver pp.ne_zero P.property)
      (inferInstance : P.val.IsPrime)
    rw [← ord_mapped ur pr nj,h,ordI_sq]
    exact dvd_mul_right _ _
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors J) (k:=2) even
  have e : J = s.prod^2 := by rw [← prod_normalizedFactors_eq_self nj,hs,Multiset.prod_nsmul]
  refine ⟨s.prod,e,ideal_square_inj ?_⟩
  rw [← Ideal.map_pow,← e,h]

theorem invariant_descend (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1) (I : NI F)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           σ • I.val = I.val) :
    ∃ A : NI E, A.val.map (algebraMap (𝓞 E) (𝓞 F)) = I.val := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have ni := nonZeroDivisors.ne_zero I.property
  have h := norm_product deg σ ns ni
  change σ • I.val = I.val at fix
  change (Ideal.relNorm (𝓞 E) I.val).map (algebraMap (𝓞 E) (𝓞 F)) = I.val * (σ • I.val) at h
  rw [fix,← sq] at h
  have nn : Ideal.relNorm (𝓞 E) I.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp ni
  obtain ⟨A,e,t⟩ := square_descend ur nn h
  exact ⟨⟨A,mem_nonZeroDivisors_of_ne_zero (by intro z; apply nn; rw [e,z,zero_pow (by decide)])⟩,t⟩

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem fixed_witness (σ : Gal(F/E)) (I : NI F)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           conjugateC F σ (ClassGroup.mk0 I) = ClassGroup.mk0 I) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    ∃ (x y : 𝓞 F) (u : (𝓞 E)ˣ), x ≠ 0 ∧ y ≠ 0 ∧
      Ideal.span {x} * I.val = Ideal.span {y} * (σ • I.val) ∧
      Algebra.norm E ((x:F)/(y:F)) = (u:E) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  change conjugateC F σ (ClassGroup.mk0 I) = ClassGroup.mk0 I at fix
  rw [conjugateC_mk] at fix
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp fix.symm
  change Ideal.span {x} * I.val = Ideal.span {y} * (σ • I.val) at h
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,Ideal.relNorm_smul] at t
  have n : Ideal.relNorm (𝓞 E) I.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero I.property)
  obtain ⟨u,hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ n t)).symm
  refine ⟨x,y,u,nx,ny,h,?_⟩
  have ne : (y:F) ≠ 0 := fun e => ny (Subtype.ext e)
  apply mul_left_cancel₀ (show Algebra.norm E (y:F) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp ne)
  rw [← map_mul,mul_div_cancel₀ _ ne,← norm_as_field,← norm_as_field]
  exact congrArg Subtype.val hu.symm

theorem unit_norm_rep [IsTotallyReal E] (deg : finrank E F = 2)
    {v : F} {u : (𝓞 E)ˣ} (hv : Algebra.norm E v = (u:E)) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ),
      Algebra.norm E (v / algebraMap E F (r:E)) = (unitRep E i.val:E) := by
  obtain ⟨i,r,e⟩ := unit_cover E u
  have h : Algebra.norm E (v / algebraMap E F (r:E)) = (unitRep E i:E) := by
    have nr : algebraMap E F (r:E) ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr
      (fun h => r.ne_zero (Subtype.ext h))
    apply mul_right_cancel₀ (show Algebra.norm E (algebraMap E F (r:E)) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp nr)
    rw [← map_mul,div_mul_cancel₀ _ nr,hv,Algebra.norm_algebraMap,deg,e]
    simp
  exact ⟨⟨i,_,h⟩,r,h⟩

end SawinTower.Factor
end

section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] [IsGalois E F]

theorem equal_norm_ratio (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {x y : F} (ny : y ≠ 0) (same : Algebra.norm E x = Algebra.norm E y) :
    ∃ l : 𝓞 F, l ≠ 0 ∧ x * σ (l:F) = y * (l:F) := by
  have ss (z : F) : σ (σ z) = z := by
    change (σ*σ) z = z
    rw [two_prod ((IsGalois.card_aut_eq_finrank E F).trans deg) ns ns]
    rfl
  have ne : σ y ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ny
  have eq : x * σ x = y * σ y := by rw [pair_norm deg _ ns,same,pair_norm deg _ ns]
  obtain ⟨t,ht⟩ : ∃ t : F, x * σ t + σ y * t ≠ 0 := by
    by_contra! bad
    have e := bad 1
    rw [map_one,mul_one,mul_one] at e
    have ex : x = -σ y := eq_neg_of_add_eq_zero_left e
    apply ns
    ext t
    have h := bad t
    rw [ex,neg_mul,neg_add_eq_zero] at h
    exact mul_left_cancel₀ ne h
  let z := x * σ t + σ y * t
  have hz : x * σ z = y*z := by
    unfold z
    rw [map_add,map_mul,map_mul,ss,ss]
    linear_combination t * eq
  obtain ⟨a,b,nb,e⟩ := as_frac z
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have co : ((σ • b : 𝓞 F):F) = σ (b:F) := algebraMap_galRestrict_apply (𝓞 E) σ b
  have na : a ≠ 0 := by
    intro zero
    apply mul_ne_zero ht (show (b:F) ≠ 0 from fun h => nb (Subtype.ext h))
    rw [← show (a:F) = (x * σ t + σ y * t) * (b:F) from e,zero]; rfl
  refine ⟨a * (σ • b),mul_ne_zero na ((smul_ne_zero_iff_ne σ).mpr nb),?_⟩
  change x * σ ((a:F)*((σ • b : 𝓞 F):F)) = y*((a:F)*((σ • b : 𝓞 F):F))
  rw [co,e,map_mul,map_mul,ss]
  linear_combination (b:F) * σ (b:F) * hz

end SawinTower.Factor
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

def liftU (F : Type) [Field F] [NumberField F] [Algebra E F] : (𝓞 E)ˣ →* (𝓞 F)ˣ :=
  Units.map (algebraMap (𝓞 E) (𝓞 F)).toMonoidHom

def normU (E : Type) [Field E] [NumberField E] [Algebra E F] : (𝓞 F)ˣ →* (𝓞 E)ˣ :=
  Units.map (Algebra.intNorm (𝓞 E) (𝓞 F))

theorem liftU_val (x : (𝓞 E)ˣ) : (liftU F x:F) = algebraMap E F (x:E) := rfl

theorem normU_val (x : (𝓞 F)ˣ) : (normU E x:E) = Algebra.norm E (x:F) :=
  norm_as_field E x.val

theorem val_div (x y : (𝓞 F)ˣ) : ((x/y : (𝓞 F)ˣ):F) = (x:F)/(y:F) := by
  apply (eq_div_iff (NumberField.Units.coe_ne_zero y)).mpr
  rw [← NumberField.Units.coe_mul,div_mul_cancel]

theorem inv_lift (σ : Gal(F/E)) (x : (𝓞 E)ˣ) : σ (liftU F x:F) = (liftU F x:F) := σ.commutes _

theorem twist_norm [IsTotallyReal E] (deg : finrank E F = 2)
    {α : F} {u : (𝓞 E)ˣ} (e : Algebra.norm E α = (u:E)) (v : (𝓞 F)ˣ) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ),
      Algebra.norm E (α * (v:F) / (liftU F r:F)) = (unitRep E i.val:E) := by
  apply unit_norm_rep deg (u:=u * normU E v)
  rw [map_mul,e,NumberField.Units.coe_mul,normU_val]

theorem twist_norm_signed [IsTotallyReal E] (deg : finrank E F = 2)
    {α : F} {u : (𝓞 E)ˣ} (e : Algebra.norm E α = (u:E)) (v : (𝓞 F)ˣ) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ), ∀ b : Bool,
      Algebra.norm E (α * ((v / liftU F (r * signUnit E b) : (𝓞 F)ˣ):F)) = (unitRep E i.val:E) := by
  obtain ⟨i,r,h⟩ := twist_norm deg e v
  refine ⟨i,r,fun b => ?_⟩
  rw [val_div,← mul_div_assoc,map_mul (liftU F),NumberField.Units.coe_mul,div_mul_eq_div_div]
  have nz := NumberField.Units.coe_ne_zero (liftU F (signUnit E b))
  apply mul_right_cancel₀ (show Algebra.norm E (liftU F (signUnit E b):F) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp nz)
  rw [← map_mul,div_mul_cancel₀ _ nz,h,liftU_val,Algebra.norm_algebraMap,deg]
  cases b <;> simp [signUnit]

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

def Relates (I J : Ideal (𝓞 F)) (w : F) : Prop :=
  ∃ x y : 𝓞 F, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * I = Ideal.span {y} * J ∧
    w * (y:F) = (x:F)

theorem Relates.nz {I J : Ideal (𝓞 F)} {w : F} (h : Relates I J w) : w ≠ 0 := by
  obtain ⟨x,y,nx,_,_,e⟩ := h
  intro z
  rw [z,zero_mul] at e
  exact nx (Subtype.ext e.symm)

theorem Relates.twist {I J : Ideal (𝓞 F)} {w : F} (h : Relates I J w) (u : (𝓞 F)ˣ) :
    Relates I J (w * (u:F)) := by
  obtain ⟨x,y,nx,ny,h,e⟩ := h
  refine ⟨x*u.val,y,mul_ne_zero nx u.ne_zero,ny,?_,?_⟩
  · rw [Ideal.span_singleton_mul_right_unit u.isUnit,h]
  change w * (u:F) * (y:F) = (x:F) * (u:F)
  rw [mul_right_comm,e]

theorem relate_cross {I J I' J' : Ideal (𝓞 F)} {w w' : F}
    (h : Relates I J w) (h' : Relates I' J' w') {l m : 𝓞 F}
    (e : w * (m:F) = w' * (l:F)) :
    Ideal.span {l} * I * J' = Ideal.span {m} * J * I' := by
  obtain ⟨x,y,nx,ny,h,f⟩ := h
  obtain ⟨a,b,na,nb,h',g⟩ := h'
  have t : x*b*m = a*y*l := by
    apply Subtype.ext
    change (x:F)*(b:F)*(m:F) = (a:F)*(y:F)*(l:F)
    rw [← f,← g]
    linear_combination (y:F)*(b:F)*e
  apply mul_left_cancel₀ (mul_ne_zero (span_nz na) (span_nz ny))
  calc
    _ = Ideal.span {a*y*l} * I * J' := by
      rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton]
      ac_rfl
    _ = Ideal.span {m} * (Ideal.span {x} * I) * (Ideal.span {b} * J') := by
      rw [← t,← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton]
      ac_rfl
    _ = _ := by rw [h,← h']; ac_rfl

theorem compare_descend (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1) (I J : NI F) (w z : F) (same : Algebra.norm E w = Algebra.norm E z) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    Relates I.val (σ • I.val) w → Relates J.val (σ • J.val) z →
    ∃ (l : 𝓞 F) (A : NI E), l ≠ 0 ∧ w * σ (l:F) = z * (l:F) ∧
      A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * (σ • J.val) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  intro h k
  obtain ⟨l,nl,e⟩ := equal_norm_ratio deg σ ns k.nz same
  have eq : σ • (Ideal.span {l} * I.val * (σ • J.val)) = Ideal.span {l} * I.val * (σ • J.val) := by
    have sp : σ • Ideal.span {l} = Ideal.span {σ • l} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [smul_mul',smul_mul',sp,smul_smul,two_prod ((IsGalois.card_aut_eq_finrank E F).trans deg) ns ns,one_smul]
    exact (relate_cross h k (m:=σ • l) (l:=l) (by
      rw [show ((σ • l : 𝓞 F):F) = σ (l:F) from algebraMap_galRestrict_apply (𝓞 E) σ l,e])).symm
  have nz := mul_ne_zero (mul_ne_zero (span_nz nl) (nonZeroDivisors.ne_zero I.property))
    ((smul_ne_zero_iff_ne σ).mpr (nonZeroDivisors.ne_zero J.property))
  obtain ⟨A,hA⟩ := invariant_descend deg ur σ ns ⟨_,mem_nonZeroDivisors_of_ne_zero nz⟩ eq
  exact ⟨l,A,nl,e,hA⟩

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

theorem compare_class {I J : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * J.val * B) :
    ∃ a b : 𝓞 E, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.span {algebraMap (𝓞 E) (𝓞 F) a * l} * I.val =
      Ideal.span {algebraMap (𝓞 E) (𝓞 F) b * m} * J.val := by
  obtain ⟨a,b,na,nb',e⟩ := ClassGroup.mk0_eq_mk0_iff.mp eq
  have f := congrArg (Ideal.map (algebraMap (𝓞 E) (𝓞 F))) e
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,h,k,
    ← mul_assoc,← mul_assoc,Ideal.span_singleton_mul_span_singleton,
    ← mul_assoc (Ideal.span {algebraMap (𝓞 E) (𝓞 F) b}),← mul_assoc,
    Ideal.span_singleton_mul_span_singleton] at f
  exact ⟨a,b,na,nb',mul_right_cancel₀ nb f⟩

theorem compare_class_eq {I J : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * J.val * B) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨a,b,na,nb',e⟩ := compare_class nb eq nl nm h k
  have n := FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 F)
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨_,_,mul_ne_zero ((map_ne_zero_iff _ n).mpr na) nl,
    mul_ne_zero ((map_ne_zero_iff _ n).mpr nb') nm,e⟩

theorem compare_class_unit (σ : Gal(F/E)) {I : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * I.val * B)
    {w z v : F} (p : w * σ (l:F) = v * (l:F)) (q : z * σ (m:F) = v * (m:F)) :
    ∃ u : (𝓞 F)ˣ, w * σ (u:F) = z * (u:F) := by
  obtain ⟨a,b,na,nb',e⟩ := compare_class nb eq nl nm h k
  obtain ⟨u,hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp
    (mul_right_cancel₀ (nonZeroDivisors.ne_zero I.property) e)).symm
  let x := algebraMap E F (a:E)
  let y := algebraMap E F (b:E)
  have nx : x ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun h => na (Subtype.ext h))
  have ny : y ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun h => nb' (Subtype.ext h))
  have t : y * (m:F) * (u:F) = x * (l:F) := congrArg Subtype.val hu
  have r := congrArg σ t
  rw [map_mul,map_mul,map_mul,show σ x = x from σ.commutes _,show σ y = y from σ.commutes _] at r
  refine ⟨u,mul_left_cancel₀ (mul_ne_zero ny ((map_ne_zero_iff _ σ.injective).mpr
    (show (m:F) ≠ 0 from fun h => nm (Subtype.ext h)))) ?_⟩
  linear_combination w * r + x * p - v * t - y * (u:F) * q

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

theorem remove_square (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {α z : F} {v u : (𝓞 F)ˣ} {r : (𝓞 E)ˣ}
    (h : α * ((v / liftU F r : (𝓞 F)ˣ):F) * σ (u:F) = z * (u:F))
    {t d : (𝓞 E)ˣ} (e : r / normU E u = t * d^2) :
    α * (v:F) = z * (liftU F t:F) * ((u * liftU F d : (𝓞 F)ˣ):F)^2 := by
  have q : (liftU F r:F) = (liftU F t:F) * (liftU F d:F)^2 * ((u:F) * σ (u:F)) := by
    rw [div_eq_iff_eq_mul.mp e,map_mul,map_mul,map_pow,NumberField.Units.coe_mul,
      NumberField.Units.coe_mul,NumberField.Units.coe_pow,liftU_val (F:=F) (normU E u),
      normU_val,pair_norm deg _ ns]
  rw [val_div,← mul_div_assoc,div_mul_eq_mul_div] at h
  have a := (div_eq_iff (NumberField.Units.coe_ne_zero (liftU F r))).mp h
  rw [q] at a
  rw [NumberField.Units.coe_mul]
  apply mul_right_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr (NumberField.Units.coe_ne_zero u))
  linear_combination a

theorem square_label [IsTotallyReal E] (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {α z : F} {v u : (𝓞 F)ˣ} {r : (𝓞 E)ˣ}
    (h : α * ((v / liftU F r : (𝓞 F)ˣ):F) * σ (u:F) = z * (u:F)) :
    ∃ (i : UnitIndex E) (U : (𝓞 F)ˣ),
      α * (v:F) = z * (liftU F (unitRep E i):F) * (U:F)^2 ∧
      r = unitRep E i * normU E U := by
  obtain ⟨i,d,e⟩ := unit_cover E (r / normU E u)
  refine ⟨i,u * liftU F d,remove_square deg σ ns h e,?_⟩
  have nd : normU E (liftU F d) = d^2 := by
    apply NumberField.Units.coe_injective E
    dsimp only
    rw [normU_val,liftU_val,Algebra.norm_algebraMap,deg,NumberField.Units.coe_pow]
  rw [map_mul,nd,div_eq_iff_eq_mul.mp e]
  ac_rfl

theorem square_label_unique [IsTotallyReal F] (deg : finrank E F = 2)
    {α z : F} (na : α ≠ 0) {x y : UnitIndex F} {u v : (𝓞 F)ˣ}
    (p : α * (unitRep F x:F) = z * (u:F)^2)
    (q : α * (unitRep F y:F) = z * (v:F)^2) :
    x = y ∧ normU E u = normU E v := by
  have t : (unitRep F x:F) * (v:F)^2 = (unitRep F y:F) * (u:F)^2 := by
    apply mul_left_cancel₀ na
    linear_combination (v:F)^2*p - (u:F)^2*q
  have eq : x = y := by
    apply unitRep_distinct F x y (unitRep F y * u / v)
    apply NumberField.Units.coe_injective F
    dsimp only
    rw [NumberField.Units.coe_pow,val_div,NumberField.Units.coe_mul,NumberField.Units.coe_mul,div_pow]
    apply (div_eq_iff (pow_ne_zero _ (NumberField.Units.coe_ne_zero v))).mpr
    linear_combination -(unitRep F y:F)*t
  subst y
  have e := mul_left_cancel₀ (NumberField.Units.coe_ne_zero (unitRep F x)) t
  refine ⟨rfl,?_⟩
  apply NumberField.Units.coe_injective E
  dsimp only
  rw [normU_val,normU_val]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with hh | hh
  · rw [hh]
  rw [hh,← neg_one_mul,← map_one (algebraMap E F),← map_neg,map_mul,Algebra.norm_algebraMap,deg]; simp

end SawinTower.Factor

end
end

section
/-! Use one reference representative for each normable unit. Comparing with
that representative produces a class downstairs. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

section
variable {X Y : Type} [Nonempty X]
def anchor (f : X → Y) (x : X) := Function.invFun f (f x)

theorem anchor_spec (f : X → Y) (x : X) : f (anchor f x) = f x :=
  Function.invFun_eq ⟨x,rfl⟩

theorem anchor_same {f : X → Y} {x y : X} (h : f x = f y) : anchor f x = anchor f y :=
  congrArg (Function.invFun f) h
end

variable {X Y : Type} [Nonempty X]

theorem coarse_label (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1)
    (I : X → NI F) (f : X → Y) (w : X → F)
    (same : ∀ x y, f x = f y → Algebra.norm E (w x) = Algebra.norm E (w y))
    (rel : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           ∀ x, Relates (I x).val (σ • (I x).val) (w x)) :
    ∃ g : X → Y × Cl E, ∀ x y, g x = g y →
      ClassGroup.mk0 (I x) = ClassGroup.mk0 (I y) ∧
      (I x = I y → ∃ u : (𝓞 F)ˣ, w x * σ (u:F) = w y * (u:F)) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  choose l A nl e h using fun x => compare_descend deg ur σ ns (I x) (I (anchor f x))
    (w x) (w (anchor f x)) (same _ _ (anchor_spec f x).symm) (rel x) (rel _)
  refine ⟨fun x => (f x,ClassGroup.mk0 (A x)),fun x y he => ?_⟩
  obtain ⟨hf,hc⟩ := Prod.mk.inj he
  have hy := h y
  have ey := e y
  rw [← anchor_same hf] at hy ey
  have nb := (smul_ne_zero_iff_ne σ).mpr (nonZeroDivisors.ne_zero (I (anchor f x)).property)
  refine ⟨compare_class_eq nb hc (nl x) (nl y) (h x) hy,fun eq => ?_⟩
  rw [← eq] at hy
  exact compare_class_unit σ nb hc (nl x) (nl y) (h x) hy (e x) ey

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]
variable {X Y : Type} [Nonempty X]

theorem fine_label (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    (g : X → Y) (α : X → F) (na : ∀ x, α x ≠ 0)
    (j : X → UnitIndex F) (r : X → (𝓞 E)ˣ)
    (same : ∀ x y, g x = g y → α x = α y)
    (unit : ∀ x y, g x = g y → ∃ u : (𝓞 F)ˣ,
      α x * ((unitRep F (j x) / liftU F (r x) : (𝓞 F)ˣ):F) * σ (u:F) =
      α y * ((unitRep F (j y) / liftU F (r y) : (𝓞 F)ˣ):F) * (u:F)) :
    ∃ k : X → UnitIndex E, ∀ x y, g x = g y → k x = k y → j x = j y ∧ r x = r y := by
  let w (x : X) := α x * ((unitRep F (j x) / liftU F (r x) : (𝓞 F)ˣ):F)
  have aux (x : X) : ∃ (i : UnitIndex E) (U : (𝓞 F)ˣ),
      α x * (unitRep F (j x):F) = w (anchor g x) * (liftU F (unitRep E i):F) * (U:F)^2 ∧
      r x = unitRep E i * normU E U := by
    obtain ⟨u,hu⟩ := unit x (anchor g x) (anchor_spec g x).symm
    exact square_label deg σ ns hu
  choose k U h e using aux
  refine ⟨k,fun x y hg hk => ?_⟩
  have hy := h y
  rw [← same x y hg,← anchor_same hg,← hk] at hy
  obtain ⟨eq,n⟩ := square_label_unique deg (na x) (h x) hy
  exact ⟨eq,by rw [e x,e y,n,hk]⟩

theorem sign_inj (E : Type) [Field E] [NumberField E] : Function.Injective (signUnit E) := by
  intro x y h
  cases x <;> cases y <;> try rfl
  all_goals
    have t := congrArg (fun u : (𝓞 E)ˣ => (u:E)) h
    norm_num [signUnit] at t

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]

theorem upper_injection {C : Type} [Nonempty C] (I : C → NI F)
    (inj : Function.Injective (fun c => ClassGroup.mk0 (I c)))
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           ∀ c, conjugateC F σ (ClassGroup.mk0 (I c)) = ClassGroup.mk0 (I c)) :
    ∃ f : C × UnitIndex F × Bool → (GoodUnits E F × Cl E) × UnitIndex E, Function.Injective f := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have base (c : C) : ∃ (α : F) (u : (𝓞 E)ˣ),
      Relates (I c).val (σ • (I c).val) α ∧ Algebra.norm E α = (u:E) := by
    obtain ⟨x,y,u,nx,ny,h,e⟩ := fixed_witness σ (I c) (fix c)
    exact ⟨_,u,⟨x,y,nx,ny,h,div_mul_cancel₀ _ (show (y:F) ≠ 0 from fun z => ny (Subtype.ext z))⟩,e⟩
  choose α u h e using base
  choose i r t using fun c j => twist_norm_signed deg (e c) (unitRep F j)
  let X := C × UnitIndex F × Bool
  let j (x : X) := x.2.1
  let R (x : X) := r x.1 (j x) * signUnit E x.2.2
  let W (x : X) := α x.1 * ((unitRep F (j x) / liftU F (R x) : (𝓞 F)ˣ):F)
  let f (x : X) := i x.1 (j x)
  have norm (x : X) : Algebra.norm E (W x) = (unitRep E (f x).val:E) := t x.1 (j x) x.2.2
  have same (x y : X) (eq : f x = f y) : Algebra.norm E (W x) = Algebra.norm E (W y) := by
    rw [norm,norm,eq]
  obtain ⟨g,hg⟩ := coarse_label deg ur σ ns (fun x : X => I x.1) f W same
    (fun x => (h x.1).twist _)
  have fst (x y : X) (eq : g x = g y) : x.1 = y.1 := inj (hg x y eq).1
  obtain ⟨k,hk⟩ := fine_label deg σ ns g (fun x => α x.1) (fun x => (h x.1).nz) j R
    (fun x y eq => congrArg α (fst x y eq)) (fun x y eq => (hg x y eq).2 (congrArg I (fst x y eq)))
  refine ⟨fun x => (g x,k x),?_⟩
  intro x y eq
  obtain ⟨eg,ek⟩ := Prod.mk.inj eq
  have ec := fst x y eg
  obtain ⟨ej,er⟩ := hk x y eg ek
  unfold R at er
  rw [ec,ej] at er
  exact Prod.ext ec (Prod.ext ej (sign_inj E (mul_left_cancel er)))

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]
theorem upper_proved (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) :
    UpperBound E F := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  intro σ ns
  let C := (difference (conjugateC F σ)).ker
  choose I hI using fun c : C => ClassGroup.mk0_surjective c.val
  have inj : Function.Injective (fun c => ClassGroup.mk0 (I c)) := by
    intro c d he
    dsimp only at he
    rw [hI,hI] at he
    exact Subtype.ext he
  have fix (c : C) : conjugateC F σ (ClassGroup.mk0 (I c)) = ClassGroup.mk0 (I c) := by
    rw [hI]
    exact div_eq_one.mp (show conjugateC F σ c.val / c.val = 1 from c.property)
  obtain ⟨f,hf⟩ := upper_injection I inj deg ur σ ns fix
  have le := Nat.card_le_card_of_injective f hf
  have rank : finrank ℚ F = finrank ℚ E + finrank ℚ E := by
    rw [← Module.finrank_mul_finrank ℚ E F,deg,mul_two]
  rw [Nat.card_prod,Nat.card_prod,unit_index_size F,Nat.card_prod,Nat.card_prod,
    unit_index_size E,rank,pow_add,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ finrank ℚ E from by positivity)
  unfold C at le
  convert le using 1 <;> ac_rfl

def NormIndex : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ → LowerBound E F

theorem from_norm_index (lo : NormIndex) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  apply from_class_bounds
  intro K L _ _ _ _ _ _ _ _ deg ur
  exact ⟨lo K L deg ur,upper_proved deg ur⟩

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

theorem sum_fibers {A B : Type} (g : A → B) {f : A → ℝ} (hf : Summable f) :
    ∑' a, f a = ∑' b, ∑' a : {a // g a = b}, f a.val := by
  let e := Equiv.sigmaFiberEquiv g
  exact (e.tsum_eq f).symm.trans ((e.summable_iff.mpr hf).tsum_sigma)

theorem summable_fibers {A B : Type} (g : A → B) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ (∀ b, Summable fun a : {a // g a = b} => f a.val) ∧
      Summable fun b => ∑' a : {a // g a = b}, f a.val :=
  summable_partition (s:=fun b => {a | g a = b}) hf (fun i => ⟨g i,rfl,fun _ h => Eq.symm h⟩)

def wt (s : ℝ) (I : NI E) : ℝ := (absNorm I.val : ℝ) ^ (-s)

theorem wt_pos (s : ℝ) (I : NI E) : 0 < wt s I :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors I)) _

theorem wt_mul (s : ℝ) (I J : NI E) : wt s (I*J) = wt s I * wt s J := by
  unfold wt
  rw [Submonoid.coe_mul,map_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

@[simp] theorem wt_one (s : ℝ) : wt s (1 : NI E) = 1 := by simp [wt]

def Z (E : Type) [Field E] [NumberField E] (s : ℝ) := ∑' I : NI E, wt s I

theorem norm_fiber (s : ℝ) (n : ℕ) :
    ((∑' I : {I : NI E // absNorm I.val = n}, wt s I.val : ℝ):ℂ) =
      LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 E) // absNorm I = m}:ℂ)) s n := by
  by_cases hn : n = 0
  · subst n
    have : IsEmpty {I : NI E // absNorm I.val = 0} := ⟨fun I => absNorm_ne_zero_of_nonZeroDivisors I.val I.property⟩
    simp [LSeries.term_def]
  have eq : ∀ I : {I : NI E // absNorm I.val = n}, wt s I.val = (n:ℝ)^(-s) :=
    fun I => by unfold wt; rw [I.property]
  let e : {I : NI E // absNorm I.val = n} ≃ {I : Ideal (𝓞 E) // absNorm I = n} :=
    Equiv.subtypeSubtypeEquivSubtype (p:=fun I : Ideal (𝓞 E) => I ∈ (Ideal (𝓞 E))⁰) (q:=fun I => absNorm I = n) (fun h => mem_nonZeroDivisors_of_ne_zero
      (fun z => hn (h.symm.trans (absNorm_eq_zero_iff.mpr z))))
  simp_rw [eq]
  rw [tsum_const,Nat.card_congr e,nsmul_eq_mul,Real.rpow_neg (by positivity),
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast,LSeries.term_of_ne_zero hn,div_eq_mul_inv]

theorem zeta_sum (E : Type) [Field E] [NumberField E] (s : ℝ) :
    (Z E s : ℂ) = dedekindZeta E s := by
  let g (I : NI E) := absNorm I.val
  have fin (n : ℕ) : Finite {I : NI E // g I = n} := by
    let : Finite {I : Ideal (𝓞 E) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).to_subtype
    exact Finite.of_injective (fun I => (⟨I.val.val,I.property⟩ : {I : Ideal (𝓞 E) // absNorm I = n}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : {I : Ideal (𝓞 E) // absNorm I = n} => a.val) h)))
  unfold Z dedekindZeta LSeries
  simp_rw [← norm_fiber,← Complex.ofReal_tsum]
  by_cases h : Summable (wt s : NI E → ℝ)
  · exact congrArg Complex.ofReal (sum_fibers g h)
  have h' : ¬Summable (fun n => ∑' I : {I : NI E // g I = n}, wt s I.val) :=
    fun hn => h ((summable_fibers g (fun i => (wt_pos s i).le)).mpr ⟨fun n => (letI := Fintype.ofFinite {I : NI E // g I = n}; (hasSum_fintype _).summable),hn⟩)
  rw [tsum_eq_zero_of_not_summable h,tsum_eq_zero_of_not_summable h']

theorem Z_limit (E : Type) [Field E] [NumberField E] :
    Tendsto (fun s : ℝ => (s-1)*Z E s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue E)) := by
  apply tendsto_ofReal_iff.mp
  simp_rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,zeta_sum]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT E

theorem wt_eventual (E : Type) [Field E] [NumberField E] :
    ∀ᶠ s in 𝓝[>] (1:ℝ), Summable (wt s : NI E → ℝ) := by
  filter_upwards [(Z_limit E).eventually_ne (dedekindZeta_residue_ne_zero E)] with s h
  by_contra hn
  exact h (by unfold Z; rw [tsum_eq_zero_of_not_summable hn,mul_zero])

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
abbrev Pr (E : Type) [Field E] [NumberField E] := {p : Ideal (𝓞 E) // Prime p}

def pn (p : Pr E) : NI E := ⟨p.val,mem_nonZeroDivisors_of_ne_zero p.property.ne_zero⟩

def avoids (S : Finset (Pr E)) (I : NI E) := ∀ p ∈ S, ¬p.val ∣ I.val

def sift (S : Finset (Pr E)) (f : NI E → ℝ) (I : NI E) := if avoids S I then f I else 0

theorem sift_le (S : Finset (Pr E)) (f : NI E → ℝ) (I : NI E) : ‖sift S f I‖ ≤ ‖f I‖ := by
  unfold sift
  split <;> simp

theorem sift_sum {f : NI E → ℝ} (hf : Summable f) (S : Finset (Pr E)) : Summable (sift S f) :=
  Summable.of_norm_bounded hf.norm (sift_le S f)

theorem prime_not_dvd {p q : Pr E} (h : p ≠ q) : ¬p.val ∣ q.val := by
  intro e
  have a := (isPrime_of_prime p.property).isMaximal p.property.ne_zero
  have b := (isPrime_of_prime q.property).isMaximal q.property.ne_zero
  exact h (Subtype.ext (b.eq_of_le a.ne_top (Ideal.dvd_iff_le.mp e)).symm)

theorem sift_step {f : NI E → ℝ} (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset (Pr E)) (p : Pr E) (np : p ∉ S) :
    ∑' I, sift (insert p S) f I = (1 - f (pn p)) * ∑' I, sift S f I := by
  let F := fun I => sift S f I - sift (insert p S) f I
  let a : NI E → NI E := fun I => pn p * I
  have inj : Function.Injective a := fun _ _ eq => mul_left_cancel eq
  have support : Function.support F ⊆ Set.range a := by
    intro I hi
    by_cases h : p.val ∣ I.val
    · obtain ⟨J,hJ⟩ := h
      have nj : J ≠ 0 := fun z => nonZeroDivisors.ne_zero I.property (by rw [hJ,z,mul_zero])
      exact ⟨⟨J,mem_nonZeroDivisors_of_ne_zero nj⟩,Subtype.ext hJ.symm⟩
    have eq : avoids (insert p S) I ↔ avoids S I := by simp [avoids,h]
    exact (hi (by simp [F,sift,eq])).elim
  have each (I : NI E) : F (a I) = f (pn p) * sift S f I := by
    have no : ¬avoids (insert p S) (a I) := fun h =>
      h p (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    have eq : avoids S (a I) ↔ avoids S I := by
      refine ⟨fun h q hq d => h q hq (dvd_mul_of_dvd_right d _),?_⟩
      intro h q hq d
      exact h q hq ((q.property.dvd_or_dvd d).resolve_left
        (prime_not_dvd (fun e => np (e ▸ hq))))
    unfold F sift
    rw [if_neg no,sub_zero,if_congr eq rfl rfl]
    split <;> simp [a,mul]
  have sum := inj.tsum_eq support
  simp_rw [each] at sum
  rw [tsum_mul_left,show (∑' I, F I) = _ from (sift_sum hf S).tsum_sub (sift_sum hf (insert p S))] at sum
  rw [sub_mul,one_mul]
  exact (eq_sub_iff_add_eq.mpr (by linarith))

theorem sift_prod {f : NI E → ℝ} (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset (Pr E)) :
    ∑' I, sift S f I = (∏ p ∈ S, (1 - f (pn p))) * ∑' I, f I := by
  induction S using Finset.induction_on with
  | empty => simp [sift,avoids]
  | @insert p S hp ih => rw [sift_step hf mul S p hp,ih,Finset.prod_insert hp,mul_assoc]

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
theorem sift_tendsto {f : NI E → ℝ} (hf : Summable f) (one : f 1 = 1) :
    Tendsto (fun S : Finset (Pr E) => ∑' I, sift S f I) atTop (𝓝 1) := by
  let g (I : NI E) : ℝ := if I = 1 then 1 else 0
  have eq : ∑' I, g I = 1 := by simp [g]
  rw [← eq]
  apply tendsto_tsum_of_dominated_convergence hf.norm _ (Eventually.of_forall fun S => sift_le S f)
  intro I
  apply tendsto_const_nhds.congr'
  by_cases e : I = 1
  · subst I
    have ok (S : Finset (Pr E)) : avoids S 1 := fun p _ h =>
      p.property.not_unit (isUnit_of_dvd_one h)
    exact Eventually.of_forall fun S => by simp [sift,g,ok,one]
  have un : ¬IsUnit I.val := fun h => e (Subtype.ext ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm))
  obtain ⟨P,hP,h⟩ := WfDvdMonoid.exists_irreducible_factor un (nonZeroDivisors.ne_zero I.property)
  let p : Pr E := ⟨P,UniqueFactorizationMonoid.irreducible_iff_prime.mp hP⟩
  filter_upwards [eventually_ge_atTop ({p} : Finset (Pr E))] with S hp
  have bad : ¬avoids S I := fun t => t p (hp (Finset.mem_singleton_self _)) h
  simp [sift,g,e,bad]

def localProd (f : NI E → ℝ) (S : Finset (Pr E)) := ∏ p ∈ S, (1 - f (pn p))

theorem euler_limit {f : NI E → ℝ} (hf : Summable f) (one : f 1 = 1)
    (mul : ∀ I J, f (I*J) = f I * f J) :
    Tendsto (fun S => localProd f S * ∑' I, f I) atTop (𝓝 1) := by
  simpa only [sift_prod hf mul,localProd] using sift_tendsto hf one

def twistW (χ : Cl E →* ℝ) (s : ℝ) (I : NI E) := χ (ClassGroup.mk0 I) * wt s I

def classL (χ : Cl E →* ℝ) (s : ℝ) := ∑' I, twistW χ s I

theorem sign_val (χ : Cl E →* ℝ) (x : Cl E) : χ x = 1 ∨ χ x = -1 := by
  have h : IsOfFinOrder (χ x) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (Cl E), Nat.card_pos, by rw [← map_pow,pow_card_eq_one',map_one]⟩
  exact (isOfFinOrder_iff_pow_eq_one.mp h).elim fun n ⟨hn,e⟩ => by
    have a : |χ x| = 1 := (pow_left_inj₀ (abs_nonneg _) zero_le_one hn.ne').mp
      (by rw [← abs_pow,e,abs_one,one_pow])
    exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp a

theorem twist_sum (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (twistW χ s) := by
  apply Summable.of_norm_bounded h
  intro I
  rw [twistW,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (wt_pos s I)]
  rcases sign_val χ (ClassGroup.mk0 I) with t|t <;> simp [t]

theorem twist_limit (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Tendsto (fun S => localProd (twistW χ s) S * classL χ s) atTop (𝓝 1) := by
  refine euler_limit (twist_sum χ h) (by simp [twistW]) ?_
  intro I J
  rw [twistW,twistW,twistW,map_mul,map_mul,wt_mul]; ring

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

def below (E : Type) [Field E] [NumberField E] [Algebra E F] (P : Pr F) : Pr E := by
  let : P.val.IsPrime := isPrime_of_prime P.property
  exact ⟨P.val.under (𝓞 E),prime_of_isPrime (under_ne_bot _ P.property.ne_zero) inferInstance⟩

def aboveEquiv (p : Pr E) : {P : Pr F // below E P = p} ≃ p.val.primesOver (𝓞 F) where
  toFun P := ⟨P.val.val,isPrime_of_prime P.val.property,⟨(congrArg Subtype.val P.property).symm⟩⟩
  invFun P := ⟨⟨P.val,prime_of_isPrime (ne_bot_of_mem_primesOver p.property.ne_zero P.property)
    P.property.1⟩,Subtype.ext (over_def P.val p.val).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def above (F : Type) [Field F] [NumberField F] [Algebra E F] (p : Pr E) : Finset (Pr F) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : Fintype (p.val.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p.val).fintype
  have fin : Finite {P : Pr F // below E P = p} := Finite.of_equiv _ (aboveEquiv (F:=F) p).symm
  exact (show {P : Pr F | below E P = p}.Finite from fin).toFinset

@[simp] theorem mem_above {P : Pr F} {p : Pr E} : P ∈ above F p ↔ below E P = p := by
  simp [above]

theorem above_card (p : Pr E) : (above F p).card = (p.val.primesOver (𝓞 F)).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (aboveEquiv (F:=F) p)]
  have e : (↑(above F p) : Set (Pr F)) = {P : Pr F | below E P = p} := by ext; simp
  have t := congrArg Set.ncard e
  rw [Set.ncard_coe_finset,← Nat.card_coe_set_eq] at t
  exact t

def lifts (F : Type) [Field F] [NumberField F] [Algebra E F] (S : Finset (Pr E)) :=
  S.biUnion (above F)

theorem lifts_top : Tendsto (lifts F : Finset (Pr E) → Finset (Pr F)) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · exact fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left _ h
  intro P
  exact ⟨{below E P},by simp [lifts]⟩

theorem lifts_prod (S : Finset (Pr E)) (g : Pr F → ℝ) :
    ∏ P ∈ lifts F S, g P = ∏ p ∈ S, ∏ P ∈ above F p, g P := by
  apply Finset.prod_biUnion
  intro i _ j _ ne
  exact Finset.disjoint_left.mpr fun _ h k => ne ((mem_above.mp h).symm.trans (mem_above.mp k))

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem above_rel (p : Pr E) (P : Pr F) (h : P ∈ above F p) :
    relNorm (𝓞 E) P.val = p.val ^ p.val.inertiaDegIn (𝓞 F) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : p.val.IsMaximal := (isPrime_of_prime p.property).isMaximal p.property.ne_zero
  let : P.val.IsPrime := isPrime_of_prime P.property
  let : P.val.LiesOver p.val := ⟨(congrArg Subtype.val (mem_above.mp h)).symm⟩
  let : P.val.IsMaximal := (isPrime_of_prime P.property).isMaximal P.property.ne_zero
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  rw [relNorm_eq_pow_of_isMaximal P.val p.val,inertiaDegIn_eq_inertiaDeg p.val P.val Gal(F/E)]

theorem above_options (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (p : Pr E) :
    ((above F p).card = 2 ∧ p.val.inertiaDegIn (𝓞 F) = 1 ∧
      ClassGroup.mk0 (pn p) ∈ (normC E F).range) ∨
    ((above F p).card = 1 ∧ p.val.inertiaDegIn (𝓞 F) = 2) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p.val
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.val (𝓞 F) Gal(F/E)
  rw [ramificationIdxIn_eq_ramificationIdx p.val P.val Gal(F/E),local_index_one ur P.val,
    one_mul,IsGalois.card_aut_eq_finrank,deg,← above_card p] at h
  rcases (Nat.prime_two.eq_one_or_self_of_dvd (above F p).card (Dvd.intro _ h)) with a|a
  · right; rw [a,one_mul] at h; exact ⟨a,h⟩
  · left
    rw [a,two_mul] at h
    have c : (above F p).card = 2 := by omega
    have f : p.val.inertiaDegIn (𝓞 F) = 1 := by omega
    obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (show 0 < (above F p).card by omega)
    refine ⟨c,f,ClassGroup.mk0 (pn Q),?_⟩
    rw [normC_mk]
    apply congrArg ClassGroup.mk0
    apply Subtype.ext
    change relNorm (𝓞 E) Q.val = p.val
    rw [above_rel p Q hQ,f,pow_one]

theorem above_product (s : ℝ) (p : Pr E) :
    ∏ P ∈ above F p, (1 - wt s (pn P)) =
      (1 - wt s (pn p) ^ (p.val.inertiaDegIn (𝓞 F))) ^ (above F p).card := by
  apply Finset.prod_eq_pow_card
  intro P h
  have e := congrArg Ideal.absNorm (above_rel p P h)
  rw [absNorm_relNorm,map_pow] at e
  unfold wt pn
  dsimp only
  rw [e,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem prime_weight {s : ℝ} (hs : 0 < s) (p : Pr E) : wt s (pn p) < 1 := by
  have gt : 1 < absNorm p.val := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨absNorm_ne_zero_of_nonZeroDivisors (pn p),fun h => p.property.not_isUnit
      (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast gt) (neg_lt_zero.mpr hs)

theorem local_four {s : ℝ} (hs : 0 < s)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) (p : Pr E) :
    (1-wt s (pn p)) * (1-twistW χ s (pn p)) *
      (1-twistW ψ s (pn p)) * (1-twistW (χ*ψ) s (pn p)) ≤
    (∏ P ∈ above F p, (1 - wt s (pn P)))^2 := by
  rw [above_product]
  simp only [twistW,MonoidHom.mul_apply]
  rcases above_options deg ur p with ⟨a,b,c⟩|⟨a,b⟩
  · rw [a,b,hc _ c,hp _ c,pow_one]; exact le_of_eq (by ring)
  rw [a,b,pow_one]
  have h := prime_weight hs p
  have pos := wt_pos s (pn p)
  have t := mul_nonneg pos.le (sq_nonneg (1 - wt s (pn p)))
  rcases sign_val χ (ClassGroup.mk0 (pn p)) with x|x <;>
    rcases sign_val ψ (ClassGroup.mk0 (pn p)) with y|y <;>
    rw [x,y] <;> linarith

theorem local_many {s : ℝ} (hs : 0 < s)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) (S : Finset (Pr E)) :
    localProd (wt s) S * localProd (twistW χ s) S * localProd (twistW ψ s) S *
      localProd (twistW (χ*ψ) s) S ≤ (localProd (wt s) (lifts F S))^2 := by
  unfold localProd
  rw [lifts_prod,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => local_four hs deg ur χ ψ hc hp p)
  have t (f : Cl E →* ℝ) : 0 ≤ 1 - twistW f s (pn p) := by
    have x := wt_pos s (pn p)
    have y := prime_weight hs p
    unfold twistW
    rcases sign_val f (ClassGroup.mk0 (pn p)) with e|e <;> rw [e] <;> linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (prime_weight hs p).le) (t χ)) (t ψ)) (t _)

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem scale_limit {X : Type} {l : Filter X} [l.NeBot] {a b : X → ℝ} {A B : ℝ}
    (ha : Tendsto (fun x => a x * A) l (𝓝 1))
    (hb : Tendsto (fun x => b x * B) l (𝓝 1))
    (le : ∀ x, a x ≤ b x) (na : ∀ x, 0 ≤ a x) (nb : 0 ≤ B) : B ≤ A := by
  have pa : 0 ≤ A := by
    obtain ⟨x,h⟩ := (ha.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (na x) neg.le)) h
  have t := le_of_tendsto_of_tendsto' (ha.mul_const B) (hb.mul_const A)
    (fun x => show a x*A*B ≤ b x*B*A by rw [mul_right_comm]; gcongr; exact le x)
  simpa using t

theorem euler_bound {s : ℝ} (hs : 0 < s)
    (hE : Summable (wt s : NI E → ℝ)) (hF : Summable (wt s : NI F → ℝ))
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) :
    (Z F s)^2 ≤ Z E s * classL χ s * classL ψ s * classL (χ*ψ) s := by
  have a := euler_limit hE (wt_one s) (wt_mul s)
  have b := (euler_limit hF (wt_one s) (wt_mul s)).comp (lifts_top (E:=E) (F:=F))
  apply scale_limit (l:=atTop) (le:=local_many hs deg ur χ ψ hc hp) (nb:=sq_nonneg _)
  · have h := ((a.mul (twist_limit χ hE)).mul (twist_limit ψ hE)).mul (twist_limit (χ*ψ) hE)
    simp only [one_mul] at h
    exact h.congr (fun S => by dsimp [Z]; ring)
  · have h := b.pow 2
    simp only [one_pow] at h
    exact h.congr (fun S => by simp only [Function.comp_apply,mul_pow,Z])
  intro S
  have t (f : Cl E →* ℝ) : 0 ≤ localProd (twistW f s) S := by
    apply Finset.prod_nonneg
    intro p _
    have x := wt_pos s (pn p)
    have y := prime_weight hs p
    unfold twistW
    rcases sign_val f (ClassGroup.mk0 (pn p)) with e|e <;> rw [e] <;> linarith
  have n : 0 ≤ localProd (wt s) S :=
    Finset.prod_nonneg fun p _ => sub_nonneg.mpr (prime_weight hs p).le
  exact mul_nonneg (mul_nonneg (mul_nonneg n (t χ)) (t ψ)) (t _)

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
section Group
variable {G : Type} [CommGroup G] [Finite G] (H : Subgroup G)

def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
theorem bitSign_add (a b : ZMod 2) : bitSign (a+b) = bitSign a * bitSign b := by
  have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> simp [bitSign,show (1:ZMod 2)+1=0 by decide]

theorem bit_inj : Function.Injective bitSign := by
  have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  intro a b e
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> norm_num [bitSign] at *

abbrev QAdd := Additive (G ⧸ H)

theorem char_pair (square : ∀ x : G, x^2 ∈ H) (big : 2 < Nat.card (G ⧸ H)) :
    ∃ χ ψ : G →* ℝ, χ ≠ 1 ∧ ψ ≠ 1 ∧ χ*ψ ≠ 1 ∧
      (∀ x ∈ H, χ x = 1) ∧ (∀ x ∈ H, ψ x = 1) := by
  letI : Module (ZMod 2) (QAdd H) := AddCommGroup.zmodModule (by
    intro x
    obtain ⟨a,ha⟩ := (QuotientGroup.mk'_surjective H) x.toMul
    apply Additive.toMul.injective
    change x.toMul ^ (2:ℕ) = 1
    rw [← ha,← map_pow,QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (square a))
  let D := Module.Dual (ZMod 2) (QAdd H)
  have size : 2 < Nat.card D := by
    rw [← Nat.card_congr (Module.finBasis (ZMod 2) (QAdd H)).toDualEquiv.toEquiv,
      Nat.card_congr (Additive.toMul : QAdd H ≃ G ⧸ H)]
    exact big
  let : Finite D := Finite.of_equiv _ (Module.finBasis (ZMod 2) (QAdd H)).toDualEquiv.toEquiv
  let : Fintype D := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨f,_,nf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset D).card < (Finset.univ : Finset D).card by simp; omega)
  obtain ⟨g,_,ng⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0,f} : Finset D).card < (Finset.univ : Finset D).card by
      rw [Finset.card_univ]; exact lt_of_le_of_lt (Finset.card_le_two) size)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nf ng
  let q (x : G) := Additive.ofMul (QuotientGroup.mk' H x)
  let ch (a : D) : G →* ℝ := {
    toFun := fun x => bitSign (a (q x))
    map_one' := by simp [q,bitSign]
    map_mul' := by intro x y; simp [q,bitSign_add] }
  have inj : Function.Injective ch := by
    intro a b he
    ext x
    obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective H x.toMul
    have e : q z = x := congrArg Additive.ofMul hz
    rw [← e]
    exact bit_inj (DFunLike.congr_fun he z)
  have zero : ch 0 = 1 := by ext x; change bitSign ((0 : Module.Dual (ZMod 2) (QAdd H)) (q x)) = 1; rfl
  have trivial (a : D) (x : G) (hx : x ∈ H) : ch a x = 1 := by
    have t : q x = 0 := congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hx)
    change bitSign (a (q x)) = 1
    rw [t,map_zero]; rfl
  refine ⟨ch f,ch g,fun h => nf (inj (h.trans zero.symm)),fun h => ng.1 (inj (h.trans zero.symm)),
    ?_,trivial f,trivial g⟩
  intro eq
  apply ng.2
  apply inj
  ext x
  have e := DFunLike.congr_fun eq x
  change ch f x * ch g x = 1 at e
  have cases2 (a : D) : ch a x = 1 ∨ ch a x = -1 := by
    change bitSign _ = 1 ∨ bitSign _ = -1
    unfold bitSign; split <;> simp
  rcases cases2 f with h|h <;> rcases cases2 g with k|k <;> rw [h,k] at e ⊢ <;> norm_num at *
end Group

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

def BoundedAtOne (f : ℝ → ℝ) := ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), |f s| ≤ C

theorem BoundedAtOne.mul {f g : ℝ → ℝ} (hf : BoundedAtOne f) (hg : BoundedAtOne g) :
    BoundedAtOne (fun s => f s * g s) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A*B,?_⟩
  filter_upwards [hA,hB] with s a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

def ClassRegular (E : Type) [Field E] [NumberField E] :=
  ∀ χ : Cl E →* ℝ, χ ≠ 1 → BoundedAtOne (classL χ)

variable [Algebra E F] [IsGalois E F]

theorem normC_square (deg : finrank E F = 2) (x : Cl E) : x^2 ∈ (normC E F).range := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  have ne := Ideal.map_ne_bot_of_ne_bot (S:=𝓞 F) (nonZeroDivisors.ne_zero I.property)
  let J : NI F := ⟨_,mem_nonZeroDivisors_of_ne_zero ne⟩
  refine ⟨ClassGroup.mk0 J,?_⟩
  rw [normC_mk,← map_pow]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change relNorm (𝓞 E) (I.val.map (algebraMap (𝓞 E) (𝓞 F))) = I.val^2
  rw [relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg]

theorem lower_of_regular (reg : ClassRegular E) (deg : finrank E F = 2)
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) : LowerBound E F := by
  suffices t : Nat.card (Cl E ⧸ (normC E F).range) ≤ 2 by
    unfold LowerBound
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (normC E F).range]
    exact Nat.mul_le_mul_right _ t
  by_contra! big
  obtain ⟨χ,ψ,nc,np,ncp,hc,hp⟩ := char_pair _ (normC_square deg) big
  obtain ⟨C,hC⟩ := ((reg χ nc).mul (reg ψ np)).mul (reg _ ncp)
  have t : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) :=
    by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)).sub_const (1:ℝ))
  have bad := le_of_tendsto_of_tendsto ((Z_limit F).pow 2) (((Z_limit E).mul t).mul_const C) (by
    filter_upwards [wt_eventual E,wt_eventual F,hC,self_mem_nhdsWithin] with s hE hF h hs
    have pos : 0 < s := lt_trans zero_lt_one (show (1:ℝ) < s from hs)
    have nz : 0 ≤ Z E s := tsum_nonneg fun I => (wt_pos s I).le
    have a := euler_bound pos hE hF deg ur χ ψ hc hp
    have b := (le_abs_self _).trans h
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left a (sq_nonneg (s-1)) |>.trans
    convert mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg (s-1)) nz) using 1 <;> ring)
  rw [mul_zero,zero_mul] at bad
  exact (not_lt_of_ge bad) (pow_pos (dedekindZeta_residue_pos F) 2)

theorem from_regular (reg : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], ClassRegular K) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  apply from_norm_index
  intro K L _ _ _ _ _ _ _ _ deg ur
  exact lower_of_regular (reg K) deg ur

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def height (a : 𝓞 E) := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace E => w (a:E)
def floorAbs (a : 𝓞 E) := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace E => w (a:E)
def mass (a : 𝓞 E) : ℝ := absNorm (Ideal.span {a})

theorem le_height (a : 𝓞 E) (w : InfinitePlace E) : w (a:E) ≤ height a :=
  Finset.le_sup' (fun w : InfinitePlace E => w (a:E)) (Finset.mem_univ w)
theorem floor_le (a : 𝓞 E) (w : InfinitePlace E) : floorAbs a ≤ w (a:E) :=
  Finset.inf'_le (fun w : InfinitePlace E => w (a:E)) (Finset.mem_univ w)
theorem height_at (a : 𝓞 E) : ∃ w : InfinitePlace E, height a = w (a:E) := by
  obtain ⟨w,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w : InfinitePlace E => w (a:E))
  exact ⟨w,h⟩
theorem floor_at (a : 𝓞 E) : ∃ w : InfinitePlace E, floorAbs a = w (a:E) := by
  obtain ⟨w,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun w : InfinitePlace E => w (a:E))
  exact ⟨w,h⟩

theorem place_nn (w : InfinitePlace E) (a : E) : 0 ≤ w a := w.val.nonneg _
theorem place_tri (w : InfinitePlace E) (a b : E) : w (a+b) ≤ w a + w b := w.val.add_le _ _
theorem place_mul (w : InfinitePlace E) (a b : E) : w (a*b) = w a * w b := map_mul w.val _ _
theorem place_neg (w : InfinitePlace E) (a : E) : w (-a) = w a := w.val.map_neg _
theorem floor_nn (a : 𝓞 E) : 0 ≤ floorAbs a := by
  obtain ⟨w,e⟩ := floor_at a
  rw [e]; exact place_nn w _
theorem floor_pos {a : 𝓞 E} (na : a ≠ 0) : 0 < floorAbs a := by
  obtain ⟨w,e⟩ := floor_at a
  rw [e]; exact w.pos_iff.mpr (fun h => na (Subtype.ext h))
theorem floor_height (a : 𝓞 E) : floorAbs a ≤ height a :=
  (floor_le a (Classical.arbitrary (InfinitePlace E))).trans (le_height a _)
theorem height_nn (a : 𝓞 E) : 0 ≤ height a := (floor_nn a).trans (floor_height a)

theorem mass_eq (a : 𝓞 E) : mass a = ∏ w : InfinitePlace E, w (a:E) := by
  have h := prod_eq_abs_norm (a:E)
  have e (w : InfinitePlace E) : w.mult = 1 := mult_isReal ⟨w,IsTotallyReal.isReal w⟩
  simp_rw [e,pow_one] at h
  rw [h,← Algebra.coe_norm_int,mass,absNorm_span_singleton]
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Rat.cast_abs,Rat.cast_intCast]

theorem mass_hi (a : 𝓞 E) : mass a ≤ height a ^ finrank ℚ E := by
  rw [mass_eq,← real_place_card E,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod (fun w _ => place_nn _ _) fun w _ => le_height a w

theorem mass_one {a : 𝓞 E} (na : a ≠ 0) : 1 ≤ mass a := by
  unfold mass
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt absNorm_eq_zero_iff.mp (span_nz na)))

theorem mass_unit (u : (𝓞 E)ˣ) : mass u.val = 1 := by
  simp [mass,Ideal.span_singleton_eq_top.mpr u.isUnit]

theorem unit_high (u : (𝓞 E)ˣ) : 1 ≤ height u.val := by
  by_contra! h
  exact (not_lt_of_ge ((mass_unit u).ge.trans (mass_hi u.val)))
    (pow_lt_one₀ (height_nn _) h (finrank_pos (R:=ℚ) (M:=E)).ne')

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

theorem mixed_mass (a : 𝓞 E) : mixedEmbedding.norm (mixedEmbedding E (a:E)) = mass a := by
  rw [mass_eq,mixedEmbedding.norm_apply]
  apply Finset.prod_congr rfl
  intro w _
  rw [normAtPlace_apply,show w.mult = 1 from mult_isReal ⟨w,IsTotallyReal.isReal w⟩,pow_one]

theorem height_scale (E : Type) [Field E] [NumberField E] [IsTotallyReal E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ,
      height (u.val * a) ^ finrank ℚ E ≤ C * mass (u.val*a) := by
  obtain ⟨B,hB⟩ := (isBounded_normLeOne E).exists_norm_le
  let D := max 1 B
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D ^ finrank ℚ E,one_le_pow₀ hd,fun a na => ?_⟩
  have pos : 0 < mass a := zero_lt_one.trans_le (mass_one na)
  obtain ⟨u,hu⟩ := exists_unit_smul_mem (K:=E) (x:=mixedEmbedding E (a:E)) (by rw [mixed_mass]; exact pos.ne')
  let b := u.val * a
  rw [unit_smul_eq_iff_mul_eq.mpr (show u.val * a = b from rfl)] at hu
  have nb : b ≠ 0 := mul_ne_zero u.ne_zero na
  have p : 0 < mass b := zero_lt_one.trans_le (mass_one nb)
  let c := (mass b)^((finrank ℚ E:ℝ)⁻¹)
  have pc : 0 < c := Real.rpow_pos_of_pos p _
  have e : c ^ finrank ℚ E = mass b := Real.rpow_inv_natCast_pow p.le finrank_pos.ne'
  have le := hB (c⁻¹ • mixedEmbedding E (b:E)) (mem_normLeOne.mpr
    ⟨smul_mem_of_mem hu (inv_ne_zero pc.ne'),by
      rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr pc),inv_pow,e,mixed_mass,inv_mul_cancel₀ p.ne']⟩)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr pc.le)] at le
  have z : height b ≤ c * D := by
    apply (inv_mul_le_iff₀ pc).mp
    rw [norm_eq_sup'_normAtPlace] at le
    simpa only [height,normAtPlace_apply] using le.trans (le_max_right 1 B)
  refine ⟨u,?_⟩
  change height b ^ finrank ℚ E ≤ D ^ finrank ℚ E * mass b
  rw [← e,← mul_pow,mul_comm D c]
  exact pow_le_pow_left₀ (height_nn b) z _

theorem mass_floor (a : 𝓞 E) :
    mass a ≤ floorAbs a * height a ^ (finrank ℚ E - 1) := by
  obtain ⟨w,e⟩ := floor_at a
  rw [mass_eq,← Finset.mul_prod_erase _ _ (Finset.mem_univ w),e]
  apply mul_le_mul_of_nonneg_left _ (place_nn _ _)
  have t : (Finset.univ.erase w).card = finrank ℚ E - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w),Finset.card_univ,real_place_card]
  rw [← t,← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => place_nn _ _) (fun v _ => le_height a v)

theorem balanced_exists (E : Type) [Field E] [NumberField E] [IsTotallyReal E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ,
      height (u.val * a) ≤ C * floorAbs (u.val*a) := by
  obtain ⟨C,hC,h⟩ := height_scale E
  refine ⟨C,hC,fun a na => ?_⟩
  obtain ⟨u,e⟩ := h a na
  have hb := (floor_pos (mul_ne_zero u.ne_zero na)).trans_le (floor_height _)
  refine ⟨u,le_of_mul_le_mul_right ?_ (pow_pos hb (finrank ℚ E - 1))⟩
  rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ finrank ℚ E from finrank_pos),mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (mass_floor _) (zero_le_one.trans hC))

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem height_mul (a b : 𝓞 E) : height (a*b) ≤ height a * height b := by
  obtain ⟨w,e⟩ := height_at (a*b)
  rw [e]
  change w ((a:E)*(b:E)) ≤ _
  rw [place_mul]
  exact mul_le_mul (le_height a w) (le_height b w) (place_nn _ _) (height_nn _)

theorem unit_low (u : (𝓞 E)ˣ) : floorAbs u.val ≤ 1 := by
  obtain ⟨w,h⟩ := height_at (u⁻¹).val
  have le := unit_high u⁻¹
  rw [h] at le
  apply (floor_le u.val w).trans
  apply le_trans (le_mul_of_one_le_right (place_nn w (u.val:E)) le)
  rw [← place_mul,← NumberField.Units.coe_mul,mul_inv_cancel]
  exact le_of_eq (show w (1:E) = 1 from map_one w.val)

theorem unit_le_low (u : (𝓞 E)ˣ) (a : 𝓞 E) : floorAbs (u.val*a) ≤ height a := by
  obtain ⟨w,e⟩ := floor_at u.val
  have le := unit_low u
  rw [e] at le
  apply (floor_le _ w).trans
  change w ((u.val:E)*(a:E)) ≤ _
  rw [place_mul]
  exact (mul_le_of_le_one_left (place_nn _ _) le).trans (le_height _ _)

theorem high_unit (u : (𝓞 E)ˣ) (a : 𝓞 E) : height u.val * floorAbs a ≤ height (u.val*a) := by
  obtain ⟨w,e⟩ := height_at u.val
  apply le_trans _ (le_height _ w)
  change _ ≤ w ((u.val:E)*(a:E))
  rw [place_mul,e]
  exact mul_le_mul_of_nonneg_left (floor_le _ _) (place_nn _ _)

theorem bounded_units (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (K : ℝ) :
    {u : (𝓞 E)ˣ | height u.val ≤ K}.Finite := by
  have h := (Embeddings.finite_of_norm_le E ℂ K).preimage
    (NumberField.Units.coe_injective E).injOn
  apply h.subset
  exact fun u hu => ⟨u.val.property,fun φ => (le_height u.val (InfinitePlace.mk φ)).trans hu⟩

structure Cutoff (E : Type) [Field E] [NumberField E] where
  K : ℝ
  large : 1 ≤ K
  cover : ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ, 2 * height (u.val*a) ≤ K * floorAbs (u.val*a)

theorem cutoff_exists (E : Type) [Field E] [NumberField E] [IsTotallyReal E] : Nonempty (Cutoff E) := by
  obtain ⟨C,hC,h⟩ := balanced_exists E
  refine ⟨2*C,by linarith,fun a na => ?_⟩
  obtain ⟨u,e⟩ := h a na
  exact ⟨u,by rw [mul_assoc]; linarith⟩

namespace Cutoff
variable (c : Cutoff E)
theorem kp : 0 < c.K := zero_lt_one.trans_le c.large

def bump (a : 𝓞 E) := max 0 (c.K * floorAbs a - height a)

theorem bump_nn (a : 𝓞 E) : 0 ≤ c.bump a := le_max_left _ _

theorem bump_bal {a : 𝓞 E} (h : c.bump a ≠ 0) : height a < c.K * floorAbs a := by
  by_contra! bad
  exact h (max_eq_left (sub_nonpos.mpr bad))

theorem height_bound {a : 𝓞 E} {u : (𝓞 E)ˣ} (h : c.bump a ≠ 0) (g : c.bump (u.val*a) ≠ 0) :
    height u.val ≤ c.K ^ 2 := by
  have b := c.bump_bal h
  have p : 0 < floorAbs a := pos_of_mul_pos_right ((height_nn _).trans_lt b) c.kp.le
  apply le_of_mul_le_mul_right _ p
  rw [sq,mul_assoc]
  exact (high_unit u a).trans ((c.bump_bal g).le.trans (mul_le_mul_of_nonneg_left
    ((unit_le_low u a).trans b.le) c.kp.le))
end Cutoff

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

def near : Finset (𝓞 E)ˣ := (bounded_units E (c.K^2)).toFinset

theorem mem_near {u : (𝓞 E)ˣ} : u ∈ c.near ↔ height u.val ≤ c.K^2 := by
  simp [near]

theorem zero_bump : c.bump 0 = 0 := by
  have a : height (0 : 𝓞 E) = 0 := by obtain ⟨w,h⟩ := height_at (0:𝓞 E); rw [h]; exact map_zero w.val
  have b := (floor_nn (0:𝓞 E)).antisymm ((floor_height _).trans a.le)
  simp [bump,a,← b]

theorem orbit_pos {a : 𝓞 E} (na : a ≠ 0) :
    ∃ v : (𝓞 E)ˣ, floorAbs a ≤ c.bump (v.val*a) := by
  obtain ⟨v,h⟩ := c.cover a na
  refine ⟨v,le_trans ?_ (le_max_right _ _)⟩
  have t := (le_mul_of_one_le_left (floor_nn a) (unit_high v)).trans (high_unit v a)
  linarith

theorem off_near {a : 𝓞 E} (ha : c.bump a ≠ 0) (u : (𝓞 E)ˣ) (hu : u ∉ c.near) :
    c.bump (u.val*a) = 0 := by
  by_contra h
  exact hu (c.mem_near.mpr (c.height_bound ha h))

theorem orbit_sum (a : 𝓞 E) : Summable (fun u : (𝓞 E)ˣ => c.bump (u.val*a)) := by
  by_cases na : a = 0
  · subst a; simp [zero_bump]
  obtain ⟨v,hv⟩ := c.orbit_pos na
  have nz := ((floor_pos na).trans_le hv).ne'
  apply (Equiv.mulRight v).summable_iff.mp
  exact summable_of_ne_finset_zero (s:=c.near) fun u hu => by
    change c.bump ((u*v).val*a) = 0
    rw [Units.val_mul,mul_assoc]
    exact c.off_near nz u hu

def total (a : 𝓞 E) := ∑' u : (𝓞 E)ˣ, c.bump (u.val*a)
def share (a : 𝓞 E) := c.bump a / c.total a

theorem floor_total {a : 𝓞 E} (na : a ≠ 0) : floorAbs a ≤ c.total a := by
  obtain ⟨v,h⟩ := c.orbit_pos na
  exact h.trans ((c.orbit_sum a).le_tsum v fun _ _ => c.bump_nn _)

theorem total_pos {a : 𝓞 E} (na : a ≠ 0) : 0 < c.total a :=
  (floor_pos na).trans_le (c.floor_total na)

theorem total_unit (a : 𝓞 E) (v : (𝓞 E)ˣ) : c.total (v.val*a) = c.total a := by
  simpa only [total,Equiv.coe_mulRight,Units.val_mul,mul_assoc] using
    (Equiv.mulRight v).tsum_eq (fun u : (𝓞 E)ˣ => c.bump (u.val*a))

theorem share_sum {a : 𝓞 E} (na : a ≠ 0) :
    ∑' u : (𝓞 E)ˣ, c.share (u.val*a) = 1 := by
  simp_rw [share,total_unit]
  rw [tsum_div_const]
  exact div_self (c.total_pos na).ne'

theorem share_nn (a : 𝓞 E) : 0 ≤ c.share a :=
  div_nonneg (c.bump_nn a) (tsum_nonneg fun _ => c.bump_nn _)

theorem share_le (a : 𝓞 E) : c.share a ≤ 1 := by
  by_cases h : a = 0
  · simp [share,h,zero_bump]
  apply (div_le_one (c.total_pos h)).mpr
  simpa only [total,Units.val_one,one_mul] using (c.orbit_sum a).le_tsum 1 (fun _ _ => c.bump_nn _)

theorem share_total (a : 𝓞 E) : c.share a * c.total a = c.bump a := by
  by_cases h : a = 0
  · simp [share,h,zero_bump]
  exact div_mul_cancel₀ _ (c.total_pos h).ne'

end Cutoff

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem height_neg (a : 𝓞 E) : height (-a) = height a := by
  simp only [height,show ((-a : 𝓞 E):E) = -(a:E) from rfl,place_neg]

theorem height_sub_comm (a b : 𝓞 E) : height (a-b) = height (b-a) := by
  rw [← height_neg,neg_sub]

theorem place_change (a b : 𝓞 E) (w : InfinitePlace E) :
    w (a:E) ≤ w (b:E) + height (a-b) := by
  have e : (a:E) = (b:E) + ((a-b:𝓞 E):E) := by
    change (a:E) = (b:E) + ((a:E)-(b:E)); ring
  exact (congrArg (fun x : E => w x) e).le.trans
    ((place_tri w _ _).trans (add_le_add le_rfl (le_height _ w)))

theorem floor_change (a b : 𝓞 E) : floorAbs a ≤ floorAbs b + height (a-b) := by
  obtain ⟨w,h⟩ := floor_at b
  rw [h]
  exact (floor_le a w).trans (place_change a b w)

theorem height_change (a b : 𝓞 E) : height a ≤ height b + height (a-b) := by
  obtain ⟨w,h⟩ := height_at a
  rw [h]
  exact (place_change a b w).trans (add_le_add (le_height b w) le_rfl)

namespace Cutoff
variable (c : Cutoff E)

theorem bump_change (a b : 𝓞 E) :
    c.bump a - c.bump b ≤ (c.K + 1) * height (a-b) := by
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (mul_nonneg (by linarith [c.kp]) (height_nn _)) (c.bump_nn _)
  have e := height_change b a
  rw [height_sub_comm b a] at e
  have h := mul_le_mul_of_nonneg_left (floor_change a b) c.kp.le
  have t : c.K * floorAbs b - height b ≤ c.bump b := le_max_right _ _
  linarith

def coeff := (c.K+1) * c.K^2 * c.near.card

theorem coeff_nn : 0 ≤ c.coeff := by
  have := c.kp
  unfold coeff; positivity

theorem total_change (a b : 𝓞 E) (h : c.bump b ≠ 0) :
    c.total b - c.total a ≤ c.coeff * height (a-b) := by
  have ta := (c.orbit_sum a).sum_le_tsum c.near (fun _ _ => c.bump_nn _)
  unfold total
  rw [tsum_eq_sum (c.off_near h)]
  apply (sub_le_sub_left ta _).trans
  rw [← Finset.sum_sub_distrib]
  have t (u : (𝓞 E)ˣ) (hu : u ∈ c.near) :
      c.bump (u.val*b) - c.bump (u.val*a) ≤ (c.K+1) * (c.K^2 * height (a-b)) := by
    apply (c.bump_change _ _).trans
    rw [← mul_sub,height_sub_comm a b]
    exact mul_le_mul_of_nonneg_left ((height_mul _ _).trans
      (mul_le_mul_of_nonneg_right (c.mem_near.mp hu) (height_nn _))) (by linarith [c.kp])
  apply (Finset.sum_le_card_nsmul _ _ _ t).trans
  rw [nsmul_eq_mul,coeff]
  exact le_of_eq (by ring)

theorem share_change (a b : 𝓞 E) :
    (c.share a - c.share b) * floorAbs a ≤ (c.K+1+c.coeff) * height (a-b) := by
  have nn := height_nn (a-b)
  have kk := c.kp
  have cn := c.coeff_nn
  by_cases le : c.share a ≤ c.share b
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (floor_nn a)).trans (by positivity)
  have na : a ≠ 0 := by
    intro h
    apply le
    simpa [h,share,zero_bump] using c.share_nn b
  apply (mul_le_mul_of_nonneg_left (c.floor_total na) (sub_nonneg.mpr (le_of_not_ge le))).trans
  have sub : c.share b * (c.total b - c.total a) ≤ c.coeff * height (a-b) := by
    by_cases hb : c.bump b = 0
    · rw [share,hb,zero_div,zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left (c.total_change a b hb) (c.share_nn b)).trans
      (mul_le_of_le_one_left (by positivity) (c.share_le b))
  linarith [c.share_total a,c.share_total b,c.bump_change a b]

end Cutoff
end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem inv_bernoulli {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 - n*x ≤ ((1+x)⁻¹)^n := by
  have p : 0 < 1+x := by linarith
  have h : 1-x ≤ (1+x)⁻¹ := by rw [← one_div,le_div_iff₀ p]; nlinarith [sq_nonneg x]
  have t := one_add_mul_le_pow (show -2 ≤ (1+x)⁻¹ - 1 by linarith [inv_pos.mpr p]) n
  rw [show 1+((1+x)⁻¹-1) = (1+x)⁻¹ by ring] at t
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]) t

theorem mass_change (a b : 𝓞 E) (na : a ≠ 0) :
    mass b ≤ mass a * (1 + height (a-b) / floorAbs a) ^ finrank ℚ E := by
  have p := floor_pos na
  have nn := height_nn (a-b)
  rw [mass_eq,mass_eq,← real_place_card E,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => place_nn _ _)
  intro w _
  have h := place_change b a w
  rw [height_sub_comm b a] at h
  rw [mul_add,mul_one]
  apply h.trans
  apply add_le_add le_rfl
  rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
  exact mul_le_mul_of_nonneg_right (floor_le _ w) nn

theorem mass_decay {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) {a b : 𝓞 E} (na : a ≠ 0) (nb : b ≠ 0) :
    (mass a)^(-s) - (mass b)^(-s) ≤
      (mass a)^(-s) * ((2 * finrank ℚ E : ℕ) * (height (a-b) / floorAbs a)) := by
  let x := height (a-b) / floorAbs a
  have nx : 0 ≤ x := div_nonneg (height_nn _) (floor_nn _)
  have p : 0 < 1 + x := by linarith
  have pa := (zero_lt_one.trans_le (mass_one na) : 0 < mass a)
  have pb := (zero_lt_one.trans_le (mass_one nb) : 0 < mass b)
  have low := Real.rpow_le_rpow_of_nonpos pb (mass_change a b na) (show -s ≤ 0 by linarith)
  rw [Real.mul_rpow pa.le (by positivity),← Real.rpow_natCast_mul (by positivity)] at low
  have t : ((1+x)⁻¹) ^ (2 * finrank ℚ E) ≤ (1+x) ^ ((finrank ℚ E:ℝ) * -s) := by
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg p.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) (finrank ℚ E))]
  have u := (mul_le_mul_of_nonneg_left ((inv_bernoulli nx _).trans t)
    (Real.rpow_pos_of_pos pa (-s)).le).trans low
  change _ ≤ mass a ^ (-s) * ((2 * finrank ℚ E : ℕ) * x)
  linarith

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

def exponent (E : Type) [Field E] [NumberField E] : ℝ := 1 + (finrank ℚ E:ℝ)⁻¹

theorem exponent_gt (E : Type) [Field E] [NumberField E] : 1 < exponent E := by
  have h : 0 < finrank ℚ E := finrank_pos
  unfold exponent
  exact lt_add_of_pos_right _ (by positivity)

def weighted (s : ℝ) (a : 𝓞 E) := c.share a * (mass a)^(-s)
def major (s : ℝ) (a : 𝓞 E) := if c.bump a = 0 then 0 else (mass a)^(-s)
def slope := (c.K+1+c.coeff + (↑(2 * finrank ℚ E : ℕ):ℝ)) * c.K

theorem slope_nn : 0 ≤ c.slope := by
  have := c.kp
  have := c.coeff_nn
  unfold slope; positivity

theorem major_nn (s : ℝ) (a : 𝓞 E) : 0 ≤ c.major s a := by
  unfold major
  split
  · exact le_rfl
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem weighted_nn (s : ℝ) (a : 𝓞 E) : 0 ≤ c.weighted s a :=
  mul_nonneg (c.share_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weighted_le (s : ℝ) (a : 𝓞 E) : c.weighted s a ≤ c.major s a := by
  unfold weighted major
  split
  · next h => simp [share,h]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.share_le a)

theorem major_shift {s : ℝ} (hs : 1 ≤ s) {a : 𝓞 E} (ha : c.bump a ≠ 0) :
    (mass a)^(-s) / floorAbs a ≤ c.K * c.major (exponent E) a := by
  have na : a ≠ 0 := fun h => ha (h ▸ c.zero_bump)
  have pa := zero_lt_one.trans_le (mass_one na)
  have d : 0 < (finrank ℚ E:ℝ) := Nat.cast_pos.mpr finrank_pos
  have e : (mass a)^((finrank ℚ E:ℝ)⁻¹) ≤ c.K * floorAbs a := by
    apply le_trans _ (c.bump_bal ha).le
    rw [Real.rpow_inv_le_iff_of_pos pa.le (height_nn _) d,Real.rpow_natCast]
    exact mass_hi a
  rw [major,if_neg ha,div_le_iff₀ (floor_pos na)]
  calc
    _ ≤ (mass a)^(-(exponent E)) * (mass a)^((finrank ℚ E:ℝ)⁻¹) := by
      rw [← Real.rpow_add pa]
      exact Real.rpow_le_rpow_of_exponent_le (mass_one na) (by unfold exponent; linarith)
    _ ≤ _ := by
      rw [mul_comm c.K,mul_assoc]
      exact mul_le_mul_of_nonneg_left e (Real.rpow_pos_of_pos pa _).le

theorem weighted_shift {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (a b : 𝓞 E) :
    c.weighted s a - c.weighted s b ≤ c.slope * height (a-b) * c.major (exponent E) a := by
  have z := c.major_nn (exponent E) a
  have t := height_nn (a-b)
  have l := c.slope_nn
  by_cases h : c.bump a = 0
  · have q : c.weighted s a = 0 := by simp [weighted,share,h]
    rw [q]
    exact (sub_nonpos.mpr (c.weighted_nn s b)).trans (by positivity)
  have na : a ≠ 0 := by rintro rfl; exact h c.zero_bump
  have p := floor_pos na
  have m := Real.rpow_pos_of_pos (zero_lt_one.trans_le (mass_one na)) (-s)
  have u := (le_div_iff₀ p).mpr (c.share_change a b)
  have v : c.share b * ((mass a)^(-s)-(mass b)^(-s)) ≤
      (mass a)^(-s) * ((2 * finrank ℚ E : ℕ) * (height (a-b) / floorAbs a)) := by
    by_cases nb : b = 0
    · subst b; rw [share,zero_bump,zero_div,zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left (mass_decay hs hs' na nb) (c.share_nn b)).trans
      (mul_le_of_le_one_left (by positivity) (c.share_le b))
  let A := c.K+1+c.coeff + (↑(2 * finrank ℚ E : ℕ):ℝ)
  have nn : 0 ≤ A := by unfold A; linarith [c.kp,c.coeff_nn, Nat.cast_nonneg (α:=ℝ) (2 * finrank ℚ E)]
  calc
    _ ≤ A * height (a-b) * ((mass a)^(-s) / floorAbs a) := by
      unfold weighted A
      linear_combination (mass a)^(-s) * u + v
    _ ≤ A * height (a-b) * (c.K * c.major (exponent E) a) :=
      mul_le_mul_of_nonneg_left (c.major_shift hs h) (mul_nonneg nn t)
    _ = _ := by unfold slope A; ring

end Cutoff

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def generated (a : 𝓞 E) : NI E :=
  if ha : a = 0 then 1 else ⟨Ideal.span {a},mem_nonZeroDivisors_of_ne_zero (span_nz ha)⟩

theorem generated_val {a : 𝓞 E} (na : a ≠ 0) : (generated a).val = Ideal.span {a} := by
  simp [generated,na]

theorem generated_mk (a : 𝓞 E) : ClassGroup.mk0 (generated a) = 1 := by
  by_cases h : a = 0
  · simp [generated,h]
  exact (ClassGroup.mk0_eq_one_iff (generated a).property).mpr ⟨a,generated_val h⟩

theorem gen_wt {a : 𝓞 E} (na : a ≠ 0) (s : ℝ) : wt s (generated a) = (mass a)^(-s) := by
  rw [wt,generated_val na,mass]

theorem gen_unit {a : 𝓞 E} (na : a ≠ 0) (u : (𝓞 E)ˣ) : generated (u.val*a) = generated a := by
  apply Subtype.ext
  rw [generated_val (mul_ne_zero u.ne_zero na),generated_val na,mul_comm,
    Ideal.span_singleton_mul_right_unit u.isUnit]

theorem gen_sum {I : NI E} {a : 𝓞 E} (na : a ≠ 0) (e : generated a = I)
    (f : 𝓞 E → ℝ) (z : f 0 = 0) {v : ℝ} :
    HasSum (fun y : {x // generated x = I} => f y.val) v ↔
      HasSum (fun u : (𝓞 E)ˣ => f (u.val*a)) v := by
  let j (u : (𝓞 E)ˣ) : {x // generated x = I} := ⟨u.val*a,(gen_unit na u).trans e⟩
  have inj : Function.Injective j := fun _ _ h =>
    Units.ext (mul_right_cancel₀ na (congrArg (fun x : {x // generated x = I} => x.val) h))
  refine (inj.hasSum_iff (f:=fun x => f x.val) ?_).symm
  rintro ⟨x,hx⟩ h
  by_cases nx : x = 0
  · exact nx.symm ▸ z
  have t := congrArg Subtype.val (e.trans hx.symm)
  rw [generated_val na,generated_val nx,Ideal.span_singleton_eq_span_singleton] at t
  obtain ⟨u,hu⟩ := t
  exact (h ⟨u,Subtype.ext ((mul_comm _ _).trans hu)⟩).elim

namespace Cutoff
variable (c : Cutoff E)

theorem zero_major (s : ℝ) : c.major s 0 = 0 := by simp [major,zero_bump]
theorem zero_weighted (s : ℝ) : c.weighted s 0 = 0 := by simp [weighted,share,zero_bump]

theorem major_fiber (s : ℝ) (I : NI E) :
    ∃ v : ℝ, HasSum (fun y : {x // generated x = I} => c.major s y.val) v ∧
      v ≤ (c.near.card : ℝ) * wt s I := by
  by_cases ex : ∃ a, generated a = I ∧ c.bump a ≠ 0
  · obtain ⟨a,e,ha⟩ := ex
    have na : a ≠ 0 := by rintro rfl; exact ha c.zero_bump
    refine ⟨∑ u ∈ c.near, c.major s (u.val*a), (gen_sum na e _ (c.zero_major s)).mpr ?_,?_⟩
    · exact hasSum_sum_of_ne_finset_zero (fun u hu => by simp [major,c.off_near ha u hu])
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro u _
    rw [← e,← gen_unit na u,gen_wt (mul_ne_zero u.ne_zero na),major]
    split <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have z : (fun y : {x // generated x = I} => c.major s y.val) = fun _ => 0 := by
    funext y
    exact if_pos (by by_contra h; exact ex ⟨_,y.property,h⟩)
  rw [z]
  exact ⟨0,hasSum_zero,mul_nonneg (Nat.cast_nonneg _) (wt_pos _ _).le⟩

theorem summable_major {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : Summable (c.major s) := by
  choose v hv le using c.major_fiber s
  apply (summable_fibers generated (c.major_nn s)).mpr
  refine ⟨fun i => (hv i).summable,?_⟩
  simp_rw [(hv _).tsum_eq]
  exact Summable.of_nonneg_of_le (fun i => (hv i).tsum_eq ▸ tsum_nonneg (fun x => c.major_nn _ _))
    le (h.mul_left _)

end Cutoff
end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def partZ (C : Cl E) (s : ℝ) := ∑' I : NI E, if ClassGroup.mk0 I = C then wt s I else 0

theorem partZ_sum (C : Cl E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable fun I : NI E => if ClassGroup.mk0 I = C then wt s I else 0 := by
  apply Summable.of_nonneg_of_le _ _ h <;> intro I <;> split <;> first | exact (wt_pos s I).le | exact le_rfl

theorem partZ_pos (C : Cl E) (s : ℝ) : 0 ≤ partZ C s :=
  tsum_nonneg fun I => by split <;> first | exact (wt_pos s I).le | exact le_rfl

theorem partZ_le (C : Cl E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : partZ C s ≤ Z E s := by
  exact (partZ_sum C h).tsum_le_tsum (fun I => by split <;> first | exact le_rfl | exact (wt_pos _ _).le) h

theorem partZ_scale (J : NI E) (s : ℝ) :
    (∑' I : NI E, if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0) =
      wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  let f (I : NI E) := if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0
  have inj : Function.Injective (fun I : NI E => J*I) := fun _ _ h => mul_left_cancel h
  have supp : Function.support f ⊆ Set.range (fun I : NI E => J*I) := by
    intro I h
    by_cases d : J.val ∣ I.val
    · obtain ⟨A,hA⟩ := d
      have na : A ≠ 0 := by intro z; apply nonZeroDivisors.ne_zero I.property; rw [hA,z,mul_zero]
      exact ⟨⟨A,mem_nonZeroDivisors_of_ne_zero na⟩,Subtype.ext hA.symm⟩
    exact (h (by simp [f,d])).elim
  rw [← inj.tsum_eq supp,partZ,← tsum_mul_left]
  apply tsum_congr
  intro I
  have d : J.val ∣ (J*I).val := dvd_mul_right _ _
  have e : ClassGroup.mk0 (J*I) = 1 ↔ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := by
    rw [map_mul,mul_eq_one_iff_eq_inv']
  simp only [f,e,d,and_true,wt_mul,mul_ite,mul_zero]

namespace Cutoff
variable (c : Cutoff E)

theorem weighted_sum {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : Summable (c.weighted s) :=
  Summable.of_nonneg_of_le (c.weighted_nn s) (c.weighted_le s) (c.summable_major h)

def inIdeal (J : NI E) (s : ℝ) (a : 𝓞 E) := if a ∈ J.val then c.weighted s a else 0

theorem ideal_sum (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (c.inIdeal J s) := by
  apply Summable.of_nonneg_of_le _ _ (c.weighted_sum h) <;> intro a <;>
    unfold inIdeal <;> split <;> first | exact le_rfl | exact c.weighted_nn _ _

theorem weighted_fiber (J I : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    (∑' a : {x // generated x = I}, c.inIdeal J s a.val) =
      if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0 := by
  split
  · next e =>
    obtain ⟨a,na,eq⟩ := principal_rep I e.1
    have gen : generated a = I := Subtype.ext ((generated_val na).trans eq)
    have sum := (c.ideal_sum J h).comp_injective
      (Subtype.val_injective (p:=fun x => generated x = I))
    apply HasSum.tsum_eq
    apply (gen_sum na gen _ (by simp [inIdeal,zero_weighted])).mpr
    have each (u : (𝓞 E)ˣ) : c.inIdeal J s (u.val*a) = c.share (u.val*a)*wt s I := by
      have g := (gen_unit na u).trans gen
      have n := mul_ne_zero u.ne_zero na
      have mem : u.val*a ∈ J.val := by
        rw [← span_singleton_le_iff_mem,← generated_val n,g]
        exact Ideal.dvd_iff_le.mp e.2
      rw [inIdeal,if_pos mem,weighted,← gen_wt n,g]
    have t := (gen_sum na gen _ (by simp [inIdeal,zero_weighted])).mp sum.hasSum
    have u := t.summable
    have val : (∑' u : (𝓞 E)ˣ, c.inIdeal J s (u.val*a)) = wt s I := by
      simp_rw [each]; rw [tsum_mul_right,c.share_sum na,one_mul]
    exact val ▸ u.hasSum
  · next e =>
    refine (tsum_congr (g:=fun _ => (0:ℝ)) ?_).trans tsum_zero
    rintro ⟨a,g⟩
    change c.inIdeal J s a = 0
    by_cases na : a = 0
    · simp [na,inIdeal,zero_weighted]
    apply if_neg
    intro mem
    apply e
    rw [← g,generated_mk,generated_val na]
    exact ⟨rfl,Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr mem)⟩

theorem ideal_identity (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    (∑' a, c.inIdeal J s a) = wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  rw [sum_fibers generated (c.ideal_sum J h),← partZ_scale]
  exact tsum_congr fun I => c.weighted_fiber J I h

end Cutoff
end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

theorem error_sum : Summable (c.major (exponent E)) := by
  have near : ∀ᶠ s in 𝓝[>] (1:ℝ), s < exponent E := nhdsWithin_le_nhds (gt_mem_nhds (exponent_gt E))
  obtain ⟨s,h,he⟩ := ((wt_eventual E).and near).exists
  apply c.summable_major
  refine Summable.of_nonneg_of_le (fun i => (wt_pos _ i).le) ?_ h
  intro i
  have gt : 1 ≤ (absNorm i.val:ℝ) := by exact_mod_cast (absNorm_pos_of_nonZeroDivisors i : 1 ≤ _)
  exact Real.rpow_le_rpow_of_exponent_le gt (neg_le_neg he.le)

def cosetW (J : NI E) (r : (𝓞 E) ⧸ J.val) (s : ℝ) (a : 𝓞 E) :=
  if Ideal.Quotient.mk J.val a = r then c.weighted s a else 0
def sliceZ (J : NI E) (r : (𝓞 E) ⧸ J.val) (s : ℝ) := ∑' a, c.cosetW J r s a

theorem coset_sum (J : NI E) (r : (𝓞 E) ⧸ J.val) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (c.cosetW J r s) := by
  apply Summable.of_nonneg_of_le _ _ (c.weighted_sum h) <;> intro a <;>
    unfold cosetW <;> split <;> first | exact le_rfl | exact c.weighted_nn _ _

theorem slice_zero (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    c.sliceZ J 0 s = wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  simpa only [sliceZ,cosetW,Ideal.Quotient.eq_zero_iff_mem,inIdeal] using c.ideal_identity J h

theorem slice_change (J : NI E) (r t : (𝓞 E) ⧸ J.val) (z : 𝓞 E) (hz : Ideal.Quotient.mk J.val z = r-t)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (h : Summable (wt s : NI E → ℝ)) :
    c.sliceZ J r s - c.sliceZ J t s ≤ c.slope * height z * ∑' a, c.major (exponent E) a := by
  let f := Equiv.addRight z
  have a := (c.coset_sum J r h).comp_injective f.injective
  have b := (c.error_sum.comp_injective f.injective).mul_left (c.slope * height z)
  unfold sliceZ
  rw [← f.tsum_eq (c.cosetW J r s),← f.tsum_eq (c.major (exponent E)),← tsum_mul_left]
  change (∑' x, (c.cosetW J r s ∘ f) x) - _ ≤ _
  rw [← a.tsum_sub (c.coset_sum J t h)]
  apply (a.sub (c.coset_sum J t h)).tsum_le_tsum _ b
  intro x
  have e : Ideal.Quotient.mk J.val (x+z) = r ↔ Ideal.Quotient.mk J.val x = t := by
    rw [map_add,hz]; constructor <;> intro eq <;> linear_combination eq
  change c.cosetW J r s (x+z) - c.cosetW J t s x ≤ c.slope * height z * c.major (exponent E) (x+z)
  unfold cosetW
  by_cases eq : Ideal.Quotient.mk J.val x = t
  · rw [if_pos (e.mpr eq),if_pos eq]
    simpa only [add_sub_cancel_left] using c.weighted_shift hs hs' (x+z) x
  rw [if_neg (mt e.mp eq),if_neg eq,sub_zero]
  exact mul_nonneg (mul_nonneg c.slope_nn (height_nn _)) (c.major_nn _ _)

theorem slice_bounded (J : NI E) (r : (𝓞 E) ⧸ J.val) :
    BoundedAtOne (fun s => c.sliceZ J r s - c.sliceZ J 0 s) := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (I:=J.val) r
  refine ⟨c.slope * height z * ∑' a, c.major (exponent E) a,?_⟩
  filter_upwards [wt_eventual E,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with s h lo hi
  have a : 1 ≤ s := le_of_lt lo
  have b : s ≤ 2 := le_of_lt hi
  rw [abs_sub_le_iff]
  refine ⟨c.slice_change J r 0 z (by simp [hz]) a b h,?_⟩
  simpa only [height_neg] using c.slice_change J 0 r (-z) (by simp [hz]) a b h

end Cutoff

end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem BoundedAtOne.sum {X : Type} [Fintype X] (f : X → ℝ → ℝ)
    (h : ∀ x, BoundedAtOne (f x)) : BoundedAtOne fun s => ∑ x, f x s := by
  unfold BoundedAtOne at h
  choose C hc using h
  refine ⟨∑ x, C x,?_⟩
  filter_upwards [Filter.eventually_all.mpr hc] with s hs
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hs x)

theorem BoundedAtOne.congr {f g : ℝ → ℝ} (hf : BoundedAtOne f) (e : ∀ᶠ s in 𝓝[>] (1:ℝ), f s = g s) :
    BoundedAtOne g := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A,?_⟩
  filter_upwards [hA,e] with s h t
  exact t ▸ h

theorem BoundedAtOne.sub {f g : ℝ → ℝ} (hf : BoundedAtOne f) (hg : BoundedAtOne g) :
    BoundedAtOne fun s => f s - g s := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with s h t
  exact (abs_sub _ _).trans (add_le_add h t)

theorem bounded_const (a : ℝ) : BoundedAtOne fun _ => a := ⟨|a|,Eventually.of_forall fun _ => le_rfl⟩

namespace Cutoff
variable (c : Cutoff E)

theorem total_weighted {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    ∑' a, c.weighted s a = partZ (1 : Cl E) s := by
  simpa [inIdeal] using c.ideal_identity 1 h

theorem scaled_class (c : Cutoff E) (J : NI E) :
    BoundedAtOne fun s => partZ (1 : Cl E) s -
      (absNorm J.val:ℝ)^(1-s) * partZ (ClassGroup.mk0 J)⁻¹ s := by
  have card : Nat.card (𝓞 E ⧸ J.val) = absNorm J.val := rfl
  let : Finite (𝓞 E ⧸ J.val) := Nat.finite_of_card_ne_zero (card ▸ absNorm_ne_zero_of_nonZeroDivisors J)
  let : Fintype (𝓞 E ⧸ J.val) := Fintype.ofFinite _
  have aux := BoundedAtOne.sum (fun r s => c.sliceZ J r s - c.sliceZ J 0 s) (c.slice_bounded J)
  apply aux.congr
  filter_upwards [wt_eventual E] with s h
  have e : ∑ r, c.sliceZ J r s = partZ (1:Cl E) s := by
    unfold sliceZ
    rw [← Summable.tsum_finsetSum (f:=fun r => c.cosetW J r s) (fun r _ => c.coset_sum J r h),
      ← c.total_weighted h]
    exact tsum_congr fun a => by simp [cosetW]
  rw [Finset.sum_sub_distrib,e,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,card,nsmul_eq_mul,
    c.slice_zero J h,wt,Real.rpow_sub (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)),
    Real.rpow_one,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,mul_assoc]

end Cutoff
end SawinTower.Factor

end
end

section
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]
theorem remove_scaling (C : Cl E) {M : ℝ} (m : 1 ≤ M) :
    BoundedAtOne fun s => partZ C s - M^(1-s)*partZ C s := by
  refine ⟨Real.log M * (dedekindZeta_residue E + 1),?_⟩
  filter_upwards [wt_eventual E,self_mem_nhdsWithin,(Z_limit E).eventually
    (gt_mem_nhds (show dedekindZeta_residue E < dedekindZeta_residue E + 1 by linarith))] with s h hs hu
  have h1 : 1 ≤ s := le_of_lt hs
  have h2 : (s-1)*Z E s ≤ dedekindZeta_residue E + 1 := le_of_lt hu
  have a := Real.rpow_le_rpow_of_exponent_le m (show 1-s ≤ 0 by linarith)
  rw [Real.rpow_zero] at a
  have p := sub_nonneg.mpr a
  have q : 1 - M^(1-s) ≤ Real.log M * (s-1) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le m)]
    linarith [Real.add_one_le_exp (Real.log M*(1-s))]
  rw [show partZ C s - M^(1-s)*partZ C s = (1-M^(1-s))*partZ C s by ring,
    abs_of_nonneg (mul_nonneg p (partZ_pos C s))]
  apply (mul_le_mul_of_nonneg_left (partZ_le C h) p).trans
  apply (mul_le_mul_of_nonneg_right q ((partZ_pos C s).trans (partZ_le C h))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Real.log_nonneg m)

theorem class_diff (C : Cl E) : BoundedAtOne fun s => partZ (1:Cl E) s - partZ C s := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨c⟩ := cutoff_exists E
  have a := c.scaled_class J
  rw [hJ,inv_inv] at a
  have m : 1 ≤ (absNorm J.val:ℝ) := by exact_mod_cast (absNorm_pos_of_nonZeroDivisors J : 1 ≤ _)
  apply (a.sub (remove_scaling C m)).congr
  exact Eventually.of_forall fun s => by ring

theorem char_sum_zero [Fintype (Cl E)] (χ : Cl E →* ℝ) (ne : χ ≠ 1) :
    ∑ x, χ x = 0 := by
  obtain ⟨g,ng⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! a
    exact ne (MonoidHom.ext a)
  have e := Equiv.sum_comp (Equiv.mulLeft g) χ
  simp only [Equiv.coe_mulLeft,map_mul,← Finset.mul_sum] at e
  exact (mul_eq_zero.mp (show (χ g-1)*(∑ x,χ x)=0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr ng)

theorem expand_classL [Fintype (Cl E)] (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    classL χ s = ∑ x, χ x * partZ x s := by
  unfold classL partZ
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=fun x I => χ x * (if ClassGroup.mk0 I = x then wt s I else 0))
    (fun x _ => (partZ_sum x h).mul_left _)]
  exact tsum_congr fun I => by simp [twistW,mul_ite]

theorem class_regular (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : ClassRegular K := by
  letI := Fintype.ofFinite (Cl K)
  intro χ ne
  apply (BoundedAtOne.sum (fun x s => (-χ x)*(partZ (1:Cl K) s - partZ x s))
    (fun x => (bounded_const _).mul (class_diff x))).congr
  filter_upwards [wt_eventual K] with s h
  rw [expand_classL χ h]
  simp_rw [neg_mul,mul_sub,neg_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,char_sum_zero χ ne,zero_mul,sub_zero]

theorem solved : type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  from_regular (fun K _ _ _ => class_regular K)

end SawinTower.Factor

end
end

theorem OMA.solution : type_of% @Erdos90.erdos_90.variants.sawin_explicit :=
  SawinTower.Factor.solved
