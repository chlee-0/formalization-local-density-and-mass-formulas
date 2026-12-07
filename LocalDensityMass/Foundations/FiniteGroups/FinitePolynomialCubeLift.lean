import LocalDensityMass.Foundations.FlatDescent.FinitePolynomialTensorLift
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases

/-! The bounded polynomial representative of a whole monic-quotient
TENSOR CUBE. Nilpotents and degree zero are retained. -/
noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace LocalDensityMass.FinitePolynomialCubeLift
universe u
variable {R : Type u} [CommRing R]
abbrev TripleRing := MvPolynomial (Fin 3) R

def exponent (i : (ℕ × ℕ) × ℕ) : Fin 3 →₀ ℕ := Finsupp.single 0 i.1.1 + Finsupp.single 1 i.1.2 + Finsupp.single 2 i.2

theorem exponent_apply (i : (ℕ × ℕ) × ℕ) : exponent i 0 = i.1.1 ∧ exponent i 1 = i.1.2 ∧ exponent i 2 = i.2 := by
  simp [exponent]

theorem exponent_recover (d : Fin 3 →₀ ℕ) : exponent ((d 0,d 1),d 2) = d := by
  ext i
  fin_cases i <;> simp [exponent]

def bounded (n : ℕ) : Submodule R (TripleRing (R := R)) :=
  restrictSupport R {d | ∀ i, d i < n}

theorem mem_bounded (n : ℕ) (p : TripleRing (R := R)) :
    p ∈ bounded n ↔ ∀ d ∈ p.support, ∀ i, d i < n := Iff.rfl

def rectangleEquiv (n : ℕ) : ((Fin n × Fin n) × Fin n) ≃ {d : Fin 3 →₀ ℕ // ∀ i, d i < n} where
  toFun i := ⟨exponent ((i.1.1.val,i.1.2.val),i.2.val),by intro j;fin_cases j <;> simp [exponent]⟩
  invFun d := ((⟨d.val 0,d.property 0⟩,⟨d.val 1,d.property 1⟩),⟨d.val 2,d.property 2⟩)
  left_inv i := by ext <;> simp [exponent]
  right_inv d := by apply Subtype.ext;exact exponent_recover d.val

def boundedBasis (n : ℕ) : Module.Basis ((Fin n × Fin n) × Fin n) R (bounded (R := R) n) :=
  (basisRestrictSupport R {d : Fin 3 →₀ ℕ | ∀ i, d i < n}).reindex (rectangleEquiv n).symm

theorem boundedBasis_apply (n : ℕ) (i : (Fin n × Fin n) × Fin n) :
    ((boundedBasis (R := R) n i : bounded n) : TripleRing (R := R)) =
      monomial (exponent ((i.1.1.val,i.1.2.val),i.2.val)) 1 := by
  unfold boundedBasis
  erw [Module.Basis.reindex_apply]
  apply MvPolynomial.ext
  intro d
  change (((Finsupp.supportedEquivFinsupp (R := R)
    {e : Fin 3 →₀ ℕ | ∀ j, e j < n}).symm
      (Finsupp.single ((rectangleEquiv n) i) (1 : R))).val d) =
    (Finsupp.single (exponent ((i.1.1.val,i.1.2.val),i.2.val)) (1 : R)) d
  exact congrArg (fun q : (Fin 3 →₀ ℕ) →₀ R => q d)
    (Finsupp.supportedEquivFinsupp_symm_single (R := R) (M := R)
      {e : Fin 3 →₀ ℕ | ∀ j, e j < n} ((rectangleEquiv n) i) (1 : R))

theorem boundedBasis_repr (n : ℕ) (p : bounded (R := R) n) (i : (Fin n × Fin n) × Fin n) :
    (boundedBasis n).repr p i = p.val.coeff (exponent ((i.1.1.val,i.1.2.val),i.2.val)) := by
  rfl

variable (P : Polynomial R) (hP : P.Monic)
abbrev Quotient := AdjoinRoot P
abbrev Square := FinitePolynomialTensorLift.Square P
abbrev Cube := Square P ⊗[R] Quotient P

def tensorBasis : Module.Basis ((Fin P.natDegree × Fin P.natDegree) × Fin P.natDegree) R (Cube P) :=
  (FinitePolynomialTensorLift.tensorBasis P hP).tensorProduct (AdjoinRoot.powerBasis' hP).basis

def evaluate : TripleRing (R := R) →ₐ[R] Cube P :=
  aeval fun i : Fin 3 => if i = 0 then
    (AdjoinRoot.root P ⊗ₜ[R] (1 : Quotient P)) ⊗ₜ[R] (1 : Quotient P)
  else if i = 1 then
    ((1 : Quotient P) ⊗ₜ[R] AdjoinRoot.root P) ⊗ₜ[R] (1 : Quotient P)
  else ((1 : Quotient P) ⊗ₜ[R] (1 : Quotient P)) ⊗ₜ[R] AdjoinRoot.root P

theorem monomial_exponent (i : (ℕ × ℕ) × ℕ) :
    (monomial (exponent i) 1 : TripleRing (R := R)) =
      (X 0 ^ i.1.1 * X 1 ^ i.1.2) * X 2 ^ i.2 := by
  calc
    _ = ((monomial (Finsupp.single 0 i.1.1) (1 : R) : TripleRing (R := R)) *
        monomial (Finsupp.single 1 i.1.2) (1 : R)) * monomial (Finsupp.single 2 i.2) (1 : R) := by
      rw [monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]
      rfl
    _ = ((X 0 : TripleRing (R := R)) ^ i.1.1 * X 1 ^ i.1.2) * X 2 ^ i.2 := by
      simp [← X_pow_eq_monomial]

/-- Every bounded cube monomial maps to its triple tensor basis vector. -/
theorem evaluate_monomial (i : (Fin P.natDegree × Fin P.natDegree) × Fin P.natDegree) :
    evaluate P (monomial (exponent ((i.1.1.val,i.1.2.val),i.2.val)) 1) = tensorBasis P hP i := by
  rw [monomial_exponent]
  simp only [map_mul,map_pow,evaluate,aeval_X,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,ite_true,ite_false,
    Algebra.TensorProduct.tmul_pow,one_pow,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  unfold tensorBasis
  erw [Module.Basis.tensorProduct_apply']
  unfold FinitePolynomialTensorLift.tensorBasis
  erw [Module.Basis.tensorProduct_apply']
  erw [(AdjoinRoot.powerBasis' hP).basis_eq_pow i.1.1,
    (AdjoinRoot.powerBasis' hP).basis_eq_pow i.1.2,(AdjoinRoot.powerBasis' hP).basis_eq_pow i.2]
  rfl

def evaluateBounded : bounded (R := R) P.natDegree →ₗ[R] Cube P :=
  (evaluate P).toLinearMap.comp (bounded P.natDegree).subtype

def coordinateEquiv : bounded (R := R) P.natDegree ≃ₗ[R] Cube P :=
  (boundedBasis P.natDegree).repr.trans (tensorBasis P hP).repr.symm

/-- The quotient evaluation equals the basis equivalence. -/
theorem evaluateBounded_eq : evaluateBounded P = (coordinateEquiv P hP).toLinearMap := by
  apply (boundedBasis P.natDegree).ext
  intro i
  simp only [evaluateBounded,LinearMap.comp_apply,Submodule.subtype_apply,boundedBasis_apply]
  change evaluate P (monomial (exponent ((i.1.1.val,i.1.2.val),i.2.val)) 1) = _
  rw [evaluate_monomial P hP]
  simp [coordinateEquiv]

def lift (z : Cube P) : TripleRing (R := R) := (coordinateEquiv P hP).symm z

theorem lift_bounded (z : Cube P) : lift P hP z ∈ bounded P.natDegree :=
  ((coordinateEquiv P hP).symm z).property

theorem evaluate_lift (z : Cube P) : evaluate P (lift P hP z) = z := by
  change evaluateBounded P ((coordinateEquiv P hP).symm z) = z
  rw [evaluateBounded_eq P hP]
  exact (coordinateEquiv P hP).apply_symm_apply z

include hP in
/-- Entire bounded polynomial evaluation is injective,even if the quotient
or its tensor cube is nonreduced or zero. -/
theorem evaluate_injective : Function.Injective (evaluateBounded P) := by
  rw [evaluateBounded_eq P hP]
  exact (coordinateEquiv P hP).injective

theorem lift_unique (z : Cube P) (p : TripleRing (R := R))
    (hp : p ∈ bounded P.natDegree) (he : evaluate P p = z) : p = lift P hP z := by
  have h : (⟨p,hp⟩ : bounded P.natDegree) = (coordinateEquiv P hP).symm z := by
    apply evaluate_injective P hP
    exact he.trans (evaluate_lift P hP z).symm
  exact congrArg Subtype.val h

include hP in
/-- Constructed unique literal trivariate representative,not supplied as data. -/
theorem exists_unique_bounded_lift (z : Cube P) :
    ∃! p : TripleRing (R := R), p ∈ bounded P.natDegree ∧ evaluate P p = z := by
  exact ⟨lift P hP z,⟨lift_bounded P hP z,evaluate_lift P hP z⟩,
    fun p hp => lift_unique P hP z p hp.1 hp.2⟩

/-- Coefficient recovery through all THREE quotient tensor factors. -/
theorem lift_coefficient (z : Cube P) (i : (Fin P.natDegree × Fin P.natDegree) × Fin P.natDegree) :
    (lift P hP z).coeff (exponent ((i.1.1.val,i.1.2.val),i.2.val)) = (tensorBasis P hP).repr z i := by
  change ((coordinateEquiv P hP).symm z).val.coeff (exponent ((i.1.1.val,i.1.2.val),i.2.val)) = _
  rw [← boundedBasis_repr P.natDegree ((coordinateEquiv P hP).symm z) i]
  simp [coordinateEquiv]
include hP in
theorem cube_finite : Module.Finite R (Cube P) := Module.Finite.of_basis (tensorBasis P hP)

include hP in
theorem evaluate_eq_iff (p q : TripleRing (R := R))
    (hp : p ∈ bounded P.natDegree) (hq : q ∈ bounded P.natDegree) :
    evaluate P p = evaluate P q ↔ p = q := by
  constructor
  · intro he
    have h : (⟨p,hp⟩ : bounded P.natDegree) = ⟨q,hq⟩ := evaluate_injective P hP he
    exact congrArg Subtype.val h
  · intro h
    rw [h]

include hP in
theorem evaluate_zero_iff (p : TripleRing (R := R)) (hp : p ∈ bounded P.natDegree) :
    evaluate P p = 0 ↔ p = 0 := by
  simpa using evaluate_eq_iff P hP p 0 hp (bounded P.natDegree).zero_mem
end LocalDensityMass.FinitePolynomialCubeLift
