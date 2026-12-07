import LocalDensityMass.Foundations.HopfAlgebras.CoactionTriangularMatrices
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineGroupPointProductTest

/-! Self-field tensor cancellation preserves the group.
Whole affine tests reflect categorical multiplication. No geometric descent
or extra representation certificate is involved. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
universe u


namespace LocalDensityMass.LeftTensorGroup
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
local instance selfGroup : GrpObj (affine (A := k) (k ⊗[k] R)) := groupObject (k := k) R k

/-- Self-tensor cancellation on the same affine group. -/
def selfIso : affine (A := k) R ≅ affine (A := k) (k ⊗[k] R) :=
  ComponentAffine.algebraIso (Algebra.TensorProduct.lid k R)

/-- Every algebra-test point is recovered by the scalar-test
MulEquiv, retaining the entire coefficient square. -/
theorem points_selfIso (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) :
    points (k := k) R k T (p ≫ (selfIso (k := k) R).hom) = p := by
  have he : p ≫ (selfIso (k := k) R).hom =
      affineMap ((coordinates R p).comp (Algebra.TensorProduct.lid k R).toAlgHom) := by
    change p ≫ affineMap _ = affineMap _
    rw [affineMap_comp,affineMap_coordinates]
  rw [he,points_coordinates,coordinates_affineMap]
  rw [← affineMap_coordinates R p]
  congr 1
  ext r
  simp

/-- Self-tensor group compatibility, proved through all algebra tests. -/
theorem selfIso_isMonHom : IsMonHom (selfIso (k := k) R).hom := by
  apply AffineGroupTest.isMonHom_of_point_products (k := k) R
  intro T _ _ p q
  apply (points (k := k) R k T).injective
  rw [map_mul,points_selfIso,points_selfIso,points_selfIso]
end LocalDensityMass.LeftTensorGroup
