import LocalDensityMass.LocalDensity.Dyadic.CoframeColumns

/-! Physical matrix of a depth-scaled cotangent vector, on the
integral tangent lattice. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open AffineEtaleReduction CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory

universe u

section Integral

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance choPhysicalCoframeStableEnd : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance choPhysicalCoframeStableForms : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "B" => GroupAlgebra.carrier (L.geometricDilatationStage D m)
local instance choPhysicalCoframeGroup : GrpObj (affine (A := A) B) :=
  (L.geometricDilatationStage D m).group

/-- The physical matrix of a scaled identity cotangent vector is the
same scaled identity dual matrix, with no additional lattice factor. -/
theorem choCylinder_scaledCotangentMatrix (r : ℕ)
    (ell : identityDifferential (A := A) B →ₗ[A] A) :
    L.physicalStableMatrixMap D
      (gramCoframeScale L D r (L.cotangentKernelEquiv D m hm ell)).val =
      (D.uniformizer ^ r : A) • L.identityDualMatrix D m ell := by
  change (D.uniformizer ^ r : A) •
    ((L.cotangentTensorMap D m hm ell).val.val : Matrix (Fin n) (Fin n) A) = _
  exact congrArg (fun X : Matrix (Fin n) (Fin n) A => (D.uniformizer ^ r : A) • X)
    (L.cotangentTensorMap_matrix D m hm ell)

end Integral

/-- The scalar inclusion takes the scaled integral matrix
product to the corresponding product of field matrices. -/
theorem choCylinder_mappedMatrix_smul_mul_entry
    {A K : Type*} [CommRing A] [CommRing K] {n : ℕ}
    (f : A →+* K) (a : A) (g h : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    f (a * ∑ t, g i t * h t j) = (g.map f * (a • h).map f) i j := by
  rw [Matrix.mul_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_left_comm (f a) (f (g i t)) (f (h t j))

end LocalDensityMass.Manuscript.Section08
