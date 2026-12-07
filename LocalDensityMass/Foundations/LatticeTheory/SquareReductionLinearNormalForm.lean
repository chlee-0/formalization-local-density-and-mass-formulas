import LocalDensityMass.Foundations.LatticeTheory.SquareReductionNormalForm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Linear normal form for the entire square-relation ideal.
No independence, normal-form, finite stable closure, or field certificate.
All commutative coefficient rings and arbitrary index sets are retained. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.SquareReductionLinearNormalForm
open MvPolynomial SquareReductionNormalForm SquareReductionOverlap
universe u
variable {k I : Type u} [CommRing k]

abbrev SquarefreeExponent (I : Type u) := {d : I →₀ ℕ // ∀ i, d i < 2}

def relations (a : I → I →₀ k) : Ideal (MvPolynomial I k) :=
  Ideal.span (Set.range (SquareReductionOverlap.relation a))

def linearNormal (a : I → I →₀ k) : MvPolynomial I k →ₗ[k] MvPolynomial I k :=
  (Finsupp.linearCombination k (normal a)).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

def squarefreeSpan : Submodule k (MvPolynomial I k) :=
  Submodule.span k (Set.range fun d : SquarefreeExponent I => monomial d.val 1)

abbrev quotientMap (a : I → I →₀ k) := Ideal.Quotient.mkₐ k (relations a)

theorem linearNormal_monomial (a : I → I →₀ k) (d : I →₀ ℕ) (c : k) :
    linearNormal a (monomial d c) = c • normal a d := by
  change Finsupp.linearCombination k (normal a) (Finsupp.single d c) = _
  simp only [Finsupp.linearCombination_single]

theorem monomial_mul_linearForm (a : I →₀ k) (e : I →₀ ℕ) :
    monomial e (1 : k) * linearForm a =
      a.sum (fun j c => c • monomial (e + Finsupp.single j 1) 1) := by
  classical
  simp only [linearForm, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [X, monomial_mul_monomial, mul_one]

theorem normal_mem_squarefree (a : I → I →₀ k) (d : I →₀ ℕ) :
    normal a d ∈ squarefreeSpan (k := k) (I := I) := by
  classical
  induction hn : weight d using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : ∃ i, 2 ≤ d i
    · obtain ⟨i, hi⟩ := hd
      rw [normal_square a d i hi]
      apply Submodule.sum_mem
      intro j hj
      apply Submodule.smul_mem
      apply ih _ _ _ rfl
      rw [← hn]
      exact child_lt d i hi j
    · have hf : ∀ i, d i < 2 := fun i => Nat.lt_of_not_ge (fun h => hd ⟨i,h⟩)
      rw [normal_squarefree a d hf]
      exact Submodule.subset_span ⟨⟨d,hf⟩,rfl⟩

theorem linearNormal_mem_squarefree (a : I → I →₀ k) (p : MvPolynomial I k) :
    linearNormal a p ∈ squarefreeSpan (k := k) (I := I) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [linearNormal_monomial]
    exact Submodule.smul_mem _ c (normal_mem_squarefree a d)
  | add p q hp hq => simpa only [map_add] using Submodule.add_mem _ hp hq

theorem linearNormal_eq_self (a : I → I →₀ k) {p : MvPolynomial I k}
    (hp : p ∈ squarefreeSpan (k := k) (I := I)) : linearNormal a p = p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨d,rfl⟩ := hp
    rw [linearNormal_monomial, one_smul, normal_squarefree a d.val d.property]
  | zero => exact map_zero _
  | add p q _ _ hp hq => rw [map_add,hp,hq]
  | smul c p _ hp => rw [map_smul,hp]

theorem linearNormal_idempotent (a : I → I →₀ k) (p : MvPolynomial I k) :
    linearNormal a (linearNormal a p) = linearNormal a p :=
  linearNormal_eq_self a (linearNormal_mem_squarefree a p)

theorem linearNormal_monomial_relation (a : I → I →₀ k) (e : I →₀ ℕ) (c : k) (i : I) :
    linearNormal a (monomial e c * SquareReductionOverlap.relation a i) = 0 := by
  classical
  have h : linearNormal a (monomial e 1 * SquareReductionOverlap.relation a i) = 0 := by
    rw [SquareReductionOverlap.relation, mul_sub, map_sub, monomial_mul_linearForm]
    simp only [Finsupp.sum, map_sum, map_smul, linearNormal_monomial, one_smul]
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      linearNormal_monomial, one_smul, normal_square_add]
    simp only [Finsupp.sum,sub_self]
  have hc : monomial e c = c • (monomial e 1 : MvPolynomial I k) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [hc, smul_mul_assoc, map_smul, h, smul_zero]

theorem linearNormal_mul_relation (a : I → I →₀ k) (p : MvPolynomial I k) (i : I) :
    linearNormal a (p * SquareReductionOverlap.relation a i) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c => exact linearNormal_monomial_relation a e c i
  | add p q hp hq => rw [add_mul,map_add,hp,hq,add_zero]

/-- All polynomial multiples are retained during ideal induction. -/
theorem linearNormal_eq_zero_of_mem (a : I → I →₀ k) {p : MvPolynomial I k}
    (hp : p ∈ relations a) : linearNormal a p = 0 := by
  have h : ∀ q : MvPolynomial I k, linearNormal a (q * p) = 0 := by
    induction hp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact fun q => linearNormal_mul_relation a q i
    | zero => intro q; rw [mul_zero,map_zero]
    | add z w _ _ hz hw => intro q; rw [mul_add,map_add,hz q,hw q,add_zero]
    | smul r z _ hz =>
      intro q
      change linearNormal a (q * (r * z)) = 0
      rw [← mul_assoc]
      exact hz (q*r)
  simpa only [one_mul] using h 1

theorem quotient_square (a : I → I →₀ k) (i : I) :
    quotientMap a (X i ^ 2) = quotientMap a (linearForm (a i)) := by
  have h : quotientMap a (SquareReductionOverlap.relation a i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  rw [SquareReductionOverlap.relation,map_sub] at h
  exact (sub_eq_zero.mp h).symm

theorem quotient_normal (a : I → I →₀ k) (d : I →₀ ℕ) :
    quotientMap a (normal a d) = quotientMap a (monomial d 1) := by
  classical
  induction hn : weight d using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : ∃ i, 2 ≤ d i
    · obtain ⟨i, hi⟩ := hd
      let e := d - Finsupp.single i 2
      have hs : e + Finsupp.single i 2 = d := square_split d i hi
      have hc (j : I) : quotientMap a (normal a (e + Finsupp.single j 1)) =
          quotientMap a (monomial (e + Finsupp.single j 1) 1) := by
        apply ih _ _ _ rfl
        rw [← hn]
        exact child_lt d i hi j
      calc
        quotientMap a (normal a d) = quotientMap a (monomial e 1 * linearForm (a i)) := by
          rw [normal_square a d i hi,monomial_mul_linearForm]
          simp only [Finsupp.sum,map_sum,map_smul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hc j]
        _ = quotientMap a (monomial e 1 * X i ^ 2) := by
          rw [map_mul,map_mul,quotient_square]
        _ = quotientMap a (monomial d 1) := by
          rw [X_pow_eq_monomial,monomial_mul_monomial,mul_one,hs]
    · have hf : ∀ i, d i < 2 := fun i => Nat.lt_of_not_ge (fun h => hd ⟨i,h⟩)
      rw [normal_squarefree a d hf]

/-- The quotient value is unchanged on the entire polynomial ring. -/
theorem quotient_linearNormal (a : I → I →₀ k) (p : MvPolynomial I k) :
    quotientMap a (linearNormal a p) = quotientMap a p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [linearNormal_monomial,map_smul,quotient_normal]
    rw [← map_smul]
    congr 1
    simp only [smul_monomial,smul_eq_mul,mul_one]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]

theorem sub_linearNormal_mem (a : I → I →₀ k) (p : MvPolynomial I k) :
    p - linearNormal a p ∈ relations a := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change quotientMap a (p - linearNormal a p) = 0
  rw [map_sub,quotient_linearNormal,sub_self]

/-- Exact whole defining-ideal kernel. No radical or point reduction. -/
theorem linearNormal_eq_zero_iff (a : I → I →₀ k) (p : MvPolynomial I k) :
    linearNormal a p = 0 ↔ p ∈ relations a := by
  constructor
  · intro h
    simpa only [h,sub_zero] using sub_linearNormal_mem a p
  · exact linearNormal_eq_zero_of_mem a

theorem ker_linearNormal (a : I → I →₀ k) :
    LinearMap.ker (linearNormal a) = (relations a).restrictScalars k := by
  ext p
  exact linearNormal_eq_zero_iff a p

theorem quotient_injective_on_squarefree (a : I → I →₀ k)
    {p q : MvPolynomial I k} (hp : p ∈ squarefreeSpan (k := k) (I := I))
    (hq : q ∈ squarefreeSpan (k := k) (I := I))
    (h : quotientMap a p = quotientMap a q) : p = q := by
  have hz : quotientMap a (p-q) = 0 := by rw [map_sub,h,sub_self]
  have hm : p-q ∈ relations a := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hn := linearNormal_eq_zero_of_mem a hm
  rw [map_sub,linearNormal_eq_self a hp,linearNormal_eq_self a hq] at hn
  exact sub_eq_zero.mp hn

def squarefreeCombination : (SquarefreeExponent I →₀ k) →ₗ[k] MvPolynomial I k :=
  Finsupp.linearCombination k (fun d => monomial d.val 1)

def quotientCombination (a : I → I →₀ k) :
    (SquarefreeExponent I →₀ k) →ₗ[k] (MvPolynomial I k ⧸ relations a) :=
  (quotientMap a).toLinearMap.comp squarefreeCombination

theorem squarefreeCombination_mem (c : SquarefreeExponent I →₀ k) :
    squarefreeCombination c ∈ squarefreeSpan (k := k) (I := I) := by
  rw [squarefreeCombination,Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ (fun d _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨d,rfl⟩))

theorem quotientCombination_injective (a : I → I →₀ k) :
    Function.Injective (quotientCombination a) := by
  have hli : LinearIndependent k (fun d : SquarefreeExponent I =>
      (monomial d.val 1 : MvPolynomial I k)) :=
    (AddMonoidAlgebra.basis (I →₀ ℕ) k).linearIndependent.comp Subtype.val Subtype.val_injective
  intro c d h
  apply hli.finsuppLinearCombination_injective
  exact quotient_injective_on_squarefree a (squarefreeCombination_mem c)
    (squarefreeCombination_mem d) h

theorem quotientCombination_surjective (a : I → I →₀ k) :
    Function.Surjective (quotientCombination a) := by
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hm : linearNormal a p ∈ LinearMap.range (squarefreeCombination (k := k) (I := I)) := by
    rw [squarefreeCombination,Finsupp.range_linearCombination]
    exact linearNormal_mem_squarefree a p
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,?_⟩
  change quotientMap a (squarefreeCombination c) = quotientMap a p
  rw [hc,quotient_linearNormal]

/-- The whole quotient is linearly equivalent to arbitrary finite
coefficient families of squarefree monomials. -/
def quotientLinearEquiv (a : I → I →₀ k) :
    (SquarefreeExponent I →₀ k) ≃ₗ[k] (MvPolynomial I k ⧸ relations a) :=
  LinearEquiv.ofBijective (quotientCombination a)
    ⟨quotientCombination_injective a,quotientCombination_surjective a⟩

theorem quotientLinearEquiv_single (a : I → I →₀ k) (d : SquarefreeExponent I) (c : k) :
    quotientLinearEquiv a (Finsupp.single d c) = quotientMap a (monomial d.val c) := by
  change quotientMap a (squarefreeCombination (Finsupp.single d c)) = _
  rw [squarefreeCombination,Finsupp.linearCombination_single]
  congr 1
  simp only [smul_monomial,smul_eq_mul,mul_one]

end LocalDensityMass.SquareReductionLinearNormalForm
