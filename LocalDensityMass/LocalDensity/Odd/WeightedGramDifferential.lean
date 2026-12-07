import LocalDensityMass.LocalDensity.Odd.JordanBasis

/-! The weighted Gram differential in the attained-scale coordinates of the
odd Jordan basis. The block parameters are independent over every
test algebra. The weights are only used when evaluating a matrix. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- Basis indices, grouped by their attained scale. -/
abbrev GroupedIndex := Σ i : J.ScaleIndex, J.ScaleFiber i

/-- A rectangular matrix of independent coordinates for each ordered block pair. -/
abbrev BlockCoordinates (R : Type*) := (i j : J.ScaleIndex) →
  Matrix (J.ScaleFiber i) (J.ScaleFiber j) R

def BlockSymmetric {R : Type*} (S : J.BlockCoordinates R) : Prop :=
  ∀ i j, (S j i)ᵀ = S i j

variable (R : Type*) [CommRing R] [Algebra A R]

/-- The normalized Gram of the GY2 block, extended to the test algebra. -/
def normalizedGramOver (i : J.ScaleIndex) : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R :=
  (J.normalizedGram i).map (algebraMap A R)

private theorem normalizedGramOver_eq_diagonal (i : J.ScaleIndex) :
    J.normalizedGramOver R i = Matrix.diagonal (fun a => algebraMap A R (J.unit a.val : A)) := by
  ext a b
  by_cases h : a = b <;> simp [normalizedGramOver, normalizedGram, h]

private theorem normalizedGramOver_transpose (i : J.ScaleIndex) :
    (J.normalizedGramOver R i)ᵀ = J.normalizedGramOver R i := by
  simp [normalizedGramOver_eq_diagonal]

private theorem normalizedGramOver_isUnit (i : J.ScaleIndex) :
    IsUnit (J.normalizedGramOver R i) := by
  rw [normalizedGramOver_eq_diagonal]
  exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun a =>
    IsUnit.map (algebraMap A R) (J.unit a.val).isUnit)

/-- Gram matrix in the grouped coordinates, with each scale restored. -/
def groupedGram : Matrix J.GroupedIndex J.GroupedIndex R :=
  Matrix.diagonal (fun a =>
    algebraMap A R π ^ a.1.val * algebraMap A R (J.unit a.2.val : A))

/-- At the integral base, the grouped matrix recovers the pairing. -/
theorem groupedGram_pairing (x y : (i : J.ScaleIndex) → J.ScaleFiber i → A) :
    (J.groupedGram A).toBilin' (Sigma.uncurry x) (Sigma.uncurry y) =
      L.h (J.groupedCoordinates x) (J.groupedCoordinates y) := by
  rw [J.grouped_pairing, Matrix.toBilin'_apply', dotProduct, Fintype.sum_sigma]
  simp only [groupedGram, Matrix.mulVec_diagonal, Algebra.algebraMap_self_apply, Sigma.uncurry]
  apply Finset.sum_congr rfl
  intro i _
  simp only [normalizedGram, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

variable {R}

/-- The endomorphism array with block weights `π^(j-i)`, using truncated subtraction. -/
def weightedEnd (X : J.BlockCoordinates R) : Matrix J.GroupedIndex J.GroupedIndex R :=
  fun a b => algebraMap A R π ^ (b.1.val - a.1.val) * X a.1 b.1 a.2 b.2

/-- The Gram perturbation array with block weights `π^max(i,j)`. -/
def weightedGram (S : J.BlockCoordinates R) : Matrix J.GroupedIndex J.GroupedIndex R :=
  fun a b => algebraMap A R π ^ max a.1.val b.1.val * S a.1 b.1 a.2 b.2

/-- The divided linear coefficient on every test algebra. -/
def dividedDifferential : J.BlockCoordinates R →ₗ[R] J.BlockCoordinates R where
  toFun X i j := J.normalizedGramOver R i * X i j + (X j i)ᵀ * J.normalizedGramOver R j
  map_add' X Y := by
    funext i j
    change J.normalizedGramOver R i * (X i j + Y i j) +
        (X j i + Y j i)ᵀ * J.normalizedGramOver R j = _
    simp only [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
    change _ = (J.normalizedGramOver R i * X i j + (X j i)ᵀ * J.normalizedGramOver R j) +
      (J.normalizedGramOver R i * Y i j + (Y j i)ᵀ * J.normalizedGramOver R j)
    abel
  map_smul' c X := by
    funext i j
    change J.normalizedGramOver R i * (c • X i j) + (c • X j i)ᵀ * J.normalizedGramOver R j =
      c • (J.normalizedGramOver R i * X i j + (X j i)ᵀ * J.normalizedGramOver R j)
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]

theorem dividedDifferential_apply (X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.dividedDifferential X i j =
      J.normalizedGramOver R i * X i j + (X j i)ᵀ * J.normalizedGramOver R j :=
  rfl

theorem dividedDifferential_symmetric (X : J.BlockCoordinates R) :
    J.BlockSymmetric (J.dividedDifferential X) := by
  intro i j
  simp only [dividedDifferential_apply, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, normalizedGramOver_transpose]
  exact add_comm _ _

private theorem pow_weight (q : R) (i j : ℕ) : q ^ i * q ^ (j - i) = q ^ max i j := by
  rw [← pow_add]
  congr 1
  omega

/-- The undivided first-order Gram coefficient is obtained by restoring the target weights. -/
theorem weighted_linear_coefficient (X : J.BlockCoordinates R) :
    J.groupedGram R * J.weightedEnd X + (J.weightedEnd X)ᵀ * J.groupedGram R =
      J.weightedGram (J.dividedDifferential X) := by
  ext a b
  let q := algebraMap A R π
  have h₁ := pow_weight q a.1.val b.1.val
  have h₂ : q ^ (a.1.val - b.1.val) * q ^ b.1.val = q ^ max a.1.val b.1.val := by
    rw [mul_comm, pow_weight, max_comm]
  simp only [Matrix.add_apply, groupedGram, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, weightedGram, weightedEnd, dividedDifferential_apply,
    normalizedGramOver_eq_diagonal]
  let u := algebraMap A R (J.unit a.2.val : A)
  let v := algebraMap A R (J.unit b.2.val : A)
  let x := X a.1 b.1 a.2 b.2
  let y := X b.1 a.1 b.2 a.2
  change (q ^ a.1.val * u) * (q ^ (b.1.val - a.1.val) * x) +
      (q ^ (a.1.val - b.1.val) * y) * (q ^ b.1.val * v) =
        q ^ max a.1.val b.1.val * (u * x + y * v)
  calc
    _ = (q ^ a.1.val * q ^ (b.1.val - a.1.val)) * (u * x) +
          (q ^ (a.1.val - b.1.val) * q ^ b.1.val) * (y * v) := by ring
    _ = _ := by rw [h₁, h₂, mul_add]

/-- The Gram expansion at the identity over a square-zero test, with the same
independent parameters even when the uniformizer vanishes in the test algebra. -/
theorem gram_square_zero (X : J.BlockCoordinates R) (ε : R) (hε : ε * ε = 0) :
    (1 + ε • J.weightedEnd X)ᵀ * J.groupedGram R * (1 + ε • J.weightedEnd X) =
      J.groupedGram R + ε • J.weightedGram (J.dividedDifferential X) := by
  rw [← J.weighted_linear_coefficient X]
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, add_mul,
    mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hε, zero_smul,
    add_zero, smul_add]
  abel

private def half (htwo : IsUnit (2 : A)) : R :=
  algebraMap A R ((htwo.unit⁻¹ : Aˣ) : A)

private theorem half_add_half (htwo : IsUnit (2 : A)) :
    (half htwo : R) + half htwo = 1 := by
  have hh : (2 : A) * ((htwo.unit⁻¹ : Aˣ) : A) = 1 := by
    calc
      _ = (htwo.unit : A) * ((htwo.unit⁻¹ : Aˣ) : A) :=
        congrArg (fun x : A => x * ((htwo.unit⁻¹ : Aˣ) : A)) htwo.unit_spec.symm
      _ = 1 := htwo.unit.val_inv
  rw [← two_mul, half]
  simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap A R) hh

/-- A section on symmetric Gram coordinates, with the same formula on diagonal blocks. -/
def gramSection (htwo : IsUnit (2 : A)) :
    J.BlockCoordinates R →ₗ[R] J.BlockCoordinates R where
  toFun S i j := (half htwo : R) • ((J.normalizedGramOver R i)⁻¹ * S i j)
  map_add' S T := by
    funext i j
    change (half htwo : R) • ((J.normalizedGramOver R i)⁻¹ * (S i j + T i j)) = _
    rw [Matrix.mul_add, smul_add]
    rfl
  map_smul' c S := by
    funext i j
    change (half htwo : R) • ((J.normalizedGramOver R i)⁻¹ * (c • S i j)) =
      c • ((half htwo : R) • ((J.normalizedGramOver R i)⁻¹ * S i j))
    rw [Matrix.mul_smul, smul_comm]

theorem gramSection_apply (htwo : IsUnit (2 : A)) (S : J.BlockCoordinates R)
    (i j : J.ScaleIndex) :
    J.gramSection htwo S i j =
      algebraMap A R ((htwo.unit⁻¹ : Aˣ) : A) • ((J.normalizedGramOver R i)⁻¹ * S i j) :=
  rfl

/-- The section is a right inverse on every symmetric block family. -/
theorem dividedDifferential_gramSection (htwo : IsUnit (2 : A)) (S : J.BlockCoordinates R)
    (hS : J.BlockSymmetric S) :
    J.dividedDifferential (J.gramSection htwo S) = S := by
  funext i j
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (J.normalizedGramOver_isUnit R i)
  have hj := (Matrix.isUnit_iff_isUnit_det _).mp (J.normalizedGramOver_isUnit R j)
  have hleft : J.normalizedGramOver R i * J.gramSection htwo S i j =
      (half htwo : R) • S i j := by
    change J.normalizedGramOver R i * ((half htwo : R) •
      ((J.normalizedGramOver R i)⁻¹ * S i j)) = _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.one_mul]
  have hright : (J.gramSection htwo S j i)ᵀ * J.normalizedGramOver R j =
      (half htwo : R) • S i j := by
    change ((half htwo : R) • ((J.normalizedGramOver R j)⁻¹ * S j i))ᵀ *
      J.normalizedGramOver R j = _
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      normalizedGramOver_transpose, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hj, Matrix.mul_one, hS i j]
  rw [dividedDifferential_apply, hleft, hright, ← add_smul, half_add_half, one_smul]

variable {T : Type*} [CommRing T] [Algebra A T]

/-- Extension of the independent block coordinates along an algebra map. -/
def mapBlocks (f : R →ₐ[A] T) (X : J.BlockCoordinates R) : J.BlockCoordinates T :=
  fun i j => (X i j).map f

private theorem map_normalizedGramOver (f : R →ₐ[A] T) (i : J.ScaleIndex) :
    (J.normalizedGramOver R i).map f = J.normalizedGramOver T i := by
  ext a b
  exact f.commutes ((J.normalizedGram i) a b)

theorem map_dividedDifferential (f : R →ₐ[A] T) (X : J.BlockCoordinates R) :
    J.mapBlocks f (J.dividedDifferential X) = J.dividedDifferential (J.mapBlocks f X) := by
  funext i j
  rw [mapBlocks, dividedDifferential_apply, dividedDifferential_apply]
  rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    map_normalizedGramOver, map_normalizedGramOver]
  rfl

theorem map_gramSection (f : R →ₐ[A] T) (htwo : IsUnit (2 : A)) (S : J.BlockCoordinates R) :
    J.mapBlocks f (J.gramSection htwo S) = J.gramSection htwo (J.mapBlocks f S) := by
  funext i j
  have hinv : ((J.normalizedGramOver R i)⁻¹).map f = (J.normalizedGramOver T i)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← map_normalizedGramOver J f i, ← Matrix.map_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (J.normalizedGramOver_isUnit R i))]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hh : f (half htwo : R) = (half htwo : T) := f.commutes _
  change ((half htwo : R) • ((J.normalizedGramOver R i)⁻¹ * S i j)).map f =
    (half htwo : T) • ((J.normalizedGramOver T i)⁻¹ * (S i j).map f)
  rw [Matrix.map_smulₛₗ f f _ (fun _ => map_mul f _ _), Matrix.map_mul, hinv, hh]

end LocalDensity.Odd.JordanBasis
