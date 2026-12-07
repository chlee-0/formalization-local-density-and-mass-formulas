import LocalDensityMass.Foundations.FiniteGroups.FinitePolynomialCubeLift
import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleHalving
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Own strict separate-variable bounds of the whole cocycle defect.
No bound or cocycle certificate is supplied for the quotient's lift. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleBoxBounds
open PolynomialCocycleHalving
universe u v
variable {R : Type u} [CommRing R]
def box {σ : Type v} (n : ℕ) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {d | ∀ i, d i < n}

theorem mem_box_iff {σ : Type v} (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ box n ↔ ∀ d ∈ p.support, ∀ i, d i < n := Iff.rfl

theorem mem_box_degree {σ : Type v} (n : ℕ) (hn : 0 < n) (p : MvPolynomial σ R) :
    p ∈ box n ↔ ∀ i, p.degreeOf i < n := by
  simp only [mem_box_iff,degreeOf_lt_iff hn]
  exact ⟨fun h i d hd => h d hd i,fun h d hd i => h i d hd⟩

theorem pair_bounded_zero (p : PairRing (R := R))
    (hp : p ∈ FinitePolynomialTensorLift.bounded 0) : p = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  by_contra h
  have hd : d ∈ p.support := mem_support_iff.mpr (by simpa using h)
  have he := hp hd (0 : Fin 2)
  omega

theorem monomial_pair (d : Fin 2 →₀ ℕ) (c : R) :
    (monomial d c : PairRing (R := R)) = C c * (X 0 ^ d 0 * X 1 ^ d 1) := by
  calc
    _ = C c * monomial d (1 : R) := by
      change _ = monomial 0 c * monomial d (1 : R)
      rw [monomial_mul_monomial,zero_add,mul_one]
    _ = _ := by
      conv_lhs => arg 2; rw [← FinitePolynomialTensorLift.exponent_recover d,
        FinitePolynomialTensorLift.monomial_exponent]

theorem sub_monomial {σ : Type v} (x y : MvPolynomial σ R) (d : Fin 2 →₀ ℕ) (c : R) :
    sub x y (monomial d c) = C c * (x ^ d 0 * y ^ d 1) := by
  rw [monomial_pair]
  simp [sub]

/-- A target variable occurs linearly in at most ONE of the two input images. -/
def separated {σ : Type v} (x y : MvPolynomial σ R) : Prop :=
  ∀ j, (x.degreeOf j ≤ 1 ∧ y.degreeOf j = 0) ∨ (x.degreeOf j = 0 ∧ y.degreeOf j ≤ 1)

/-- Supported monomials give the strict bound;zero/empty degree is separate. -/
theorem sub_bounded {σ : Type v} (n : ℕ) (p : PairRing (R := R))
    (hp : p ∈ FinitePolynomialTensorLift.bounded n) (x y : MvPolynomial σ R)
    (hxy : separated x y) : sub x y p ∈ box n := by
  classical
  by_cases hn : n = 0
  · subst n
    rw [pair_bounded_zero p hp,map_zero]
    exact (box 0).zero_mem
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  apply (mem_box_degree n hpos _).mpr
  intro j
  have hm (d : Fin 2 →₀ ℕ) (hd : d ∈ p.support) :
      (sub x y (monomial d (p.coeff d))).degreeOf j < n := by
    rw [sub_monomial]
    have h := (degreeOf_mul_le j (C (p.coeff d)) (x ^ d 0 * y ^ d 1)).trans
      (Nat.add_le_add_left ((degreeOf_mul_le j (x ^ d 0) (y ^ d 1)).trans
        (Nat.add_le_add (degreeOf_pow_le j x (d 0)) (degreeOf_pow_le j y (d 1)))) _)
    simp only [degreeOf_C,zero_add] at h
    rcases hxy j with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hy,mul_zero,add_zero] at h
      exact (h.trans (by simpa using Nat.mul_le_mul_left (d 0) hx)).trans_lt (hp hd 0)
    · rw [hx,mul_zero,zero_add] at h
      exact (h.trans (by simpa using Nat.mul_le_mul_left (d 1) hy)).trans_lt (hp hd 1)
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact (degreeOf_sum_le j p.support _).trans_lt ((Finset.sup_lt_iff hpos).mpr hm)

/-- Literal variables with distinct indices meet the required separation condition. -/
theorem separated_variables {σ : Type v} [DecidableEq σ] (a b : σ) (hab : a ≠ b) :
    separated (X a : MvPolynomial σ R) (X b) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    intro j
    left
    have hx : (X a : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    have hy : (X b : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
    simp [hx,hy]
  · letI := hR
    intro j
    by_cases ha : a = j
    · left
      have hjb : j ≠ b := fun h => hab (ha.trans h)
      simp [degreeOf_X,ha,hjb]
    · right
      constructor
      · simp [degreeOf_X,Ne.symm ha]
      · rw [degreeOf_X]
        split_ifs <;> decide


theorem separated_sum_left :
    separated (X 0 + X 1 : TripleRing (R := R)) (X 2) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    intro j
    left
    have hx : (X 0 + X 1 : TripleRing (R := R)) = 0 := Subsingleton.elim _ _
    have hy : (X 2 : TripleRing (R := R)) = 0 := Subsingleton.elim _ _
    simp [hx,hy]
  · letI := hR
    intro j
    fin_cases j
    · left
      constructor
      · simpa [degreeOf_X] using degreeOf_add_le (0 : Fin 3) (X 0 : TripleRing (R := R)) (X 1)
      · simp [degreeOf_X]
    · left
      constructor
      · simpa [degreeOf_X] using degreeOf_add_le (1 : Fin 3) (X 0 : TripleRing (R := R)) (X 1)
      · simp [degreeOf_X]
    · right
      constructor
      · apply Nat.eq_zero_of_le_zero
        simpa [degreeOf_X] using degreeOf_add_le (2 : Fin 3) (X 0 : TripleRing (R := R)) (X 1)
      · simp [degreeOf_X]


theorem separated_sum_right :
    separated (X 0 : TripleRing (R := R)) (X 1 + X 2) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI := hR
    intro j
    left
    have hx : (X 0 : TripleRing (R := R)) = 0 := Subsingleton.elim _ _
    have hy : (X 1 + X 2 : TripleRing (R := R)) = 0 := Subsingleton.elim _ _
    simp [hx,hy]
  · letI := hR
    intro j
    fin_cases j
    · left
      constructor
      · simp [degreeOf_X]
      · apply Nat.eq_zero_of_le_zero
        simpa [degreeOf_X] using degreeOf_add_le (0 : Fin 3) (X 1 : TripleRing (R := R)) (X 2)
    · right
      constructor
      · simp [degreeOf_X]
      · simpa [degreeOf_X] using degreeOf_add_le (1 : Fin 3) (X 1 : TripleRing (R := R)) (X 2)
    · right
      constructor
      · simp [degreeOf_X]
      · simpa [degreeOf_X] using degreeOf_add_le (2 : Fin 3) (X 1 : TripleRing (R := R)) (X 2)

/-- ALL FOUR literal cocycle substitutions retain their strict coordinate bounds. -/
theorem defect_bounded (n : ℕ) (p : PairRing (R := R))
    (hp : p ∈ FinitePolynomialTensorLift.bounded n) :
    defect p ∈ FinitePolynomialCubeLift.bounded n := by
  have h1 := sub_bounded n p hp (X 1 : TripleRing (R := R)) (X 2)
    (separated_variables (R := R) (1 : Fin 3) 2 (by decide))
  have h2 := sub_bounded n p hp (X 0 + X 1 : TripleRing (R := R)) (X 2) separated_sum_left
  have h3 := sub_bounded n p hp (X 0 : TripleRing (R := R)) (X 1 + X 2) separated_sum_right
  have h4 := sub_bounded n p hp (X 0 : TripleRing (R := R)) (X 1)
    (separated_variables (R := R) (0 : Fin 3) 1 (by decide))
  exact (box n).sub_mem ((box n).add_mem ((box n).sub_mem h1 h2) h3) h4

theorem swap_bounded (n : ℕ) (p : PairRing (R := R))
    (hp : p ∈ FinitePolynomialTensorLift.bounded n) :
    swap p ∈ FinitePolynomialTensorLift.bounded n :=
  sub_bounded n p hp (X 1) (X 0)
    (separated_variables (R := R) (1 : Fin 2) 0 (by decide))

variable (P : Polynomial R) (hP : P.Monic)
/-- Whole polynomial defect reflection,including nonreduced quotient tensor cubes. -/
theorem lift_defect_reflection (z : FinitePolynomialTensorLift.Square P) :
    FinitePolynomialCubeLift.evaluate P (defect (FinitePolynomialTensorLift.lift P hP z)) = 0 ↔
      defect (FinitePolynomialTensorLift.lift P hP z) = 0 :=
  FinitePolynomialCubeLift.evaluate_zero_iff P hP _
    (defect_bounded P.natDegree _ (FinitePolynomialTensorLift.lift_bounded P hP z))

/-- Bounded swap difference gives entire polynomial symmetry reflection. -/
theorem lift_swap_reflection (z : FinitePolynomialTensorLift.Square P) :
    FinitePolynomialTensorLift.evaluate P
      (swap (FinitePolynomialTensorLift.lift P hP z) - FinitePolynomialTensorLift.lift P hP z) = 0 ↔
      swap (FinitePolynomialTensorLift.lift P hP z) = FinitePolynomialTensorLift.lift P hP z := by
  rw [FinitePolynomialTensorLift.evaluate_zero_iff P hP _
    ((FinitePolynomialTensorLift.bounded P.natDegree).sub_mem
      (swap_bounded _ _ (FinitePolynomialTensorLift.lift_bounded P hP z))
      (FinitePolynomialTensorLift.lift_bounded P hP z)),sub_eq_zero]
end LocalDensityMass.PolynomialCocycleBoxBounds
