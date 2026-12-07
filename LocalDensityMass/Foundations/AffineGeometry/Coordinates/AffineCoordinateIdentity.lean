import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.AffineGroupCoalgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

omit [GrpObj (affine (A := k) R)] in
theorem coordinates_id : coordinates R (𝟙 (affine (A := k) R)) = AlgHom.id k R := by
  have hi : affineMap (AlgHom.id k R) = 𝟙 (affine (A := k) R) := by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [← hi,coordinates_affineMap]

end LocalDensityMass.AffineGroupCoalgebra
