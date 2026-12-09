import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateMatrices

/-! Entire geometric scalar-extension equations for the coordinate action.
No scheme-unipotence formulation or unitriangular group object is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineFiniteCoordinate
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
variable (K : Type u) [Field K] [Algebra k K]

/-- All universal coordinate coefficients in the geometric scalar algebra. -/
def geometricMatrix : Matrix (Fin (dimension (k := k) R)) (Fin (dimension (k := k) R)) (K ⊗[k] R) :=
  (matrixPoint (k := k) R R (𝟙 _)).matrix.map
    (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R)

/-- Every geometric evaluation recovers precisely the OLD full coordinate action. -/
theorem geometricMatrix_evaluate {T : Type u} [CommRing T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T] (f : K ⊗[k] R →ₐ[K] T) :
    (geometricMatrix (k := k) R K).map f =
      (matrixPoint (k := k) R T
        (affineMap ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight))).matrix := by
  let q : R →ₐ[k] T := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have h := congrArg NaiveOrthogonal.Point.matrix
    (matrixPoint_natural (k := k) R R q (𝟙 _))
  have hp : pointsMap R q (𝟙 _) = affineMap q := by
    change affineMap q ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hp] at h
  exact h.symm

end LocalDensityMass.AffineFiniteCoordinate
