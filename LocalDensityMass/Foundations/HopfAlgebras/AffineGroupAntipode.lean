import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Entire involution and opposite-coproduct laws from the group inverse,
without finite type, reducedness or field-point detection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGroupCoalgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

theorem coinverse_square : (coinverse (A := k) R).comp (coinverse (A := k) R) = AlgHom.id k R := by
  have h := coordinates_inv R ((𝟙 (affine (A := k) R))⁻¹)
  rw [inv_inv, coordinates_id] at h
  exact h.symm

theorem coinverse_coproduct :
    (comultiplication (A := k) R).comp (coinverse (A := k) R) =
      (Algebra.TensorProduct.comm k R R).toAlgHom.comp
        ((Algebra.TensorProduct.map (coinverse (A := k) R) (coinverse (A := k) R)).comp
          (comultiplication (A := k) R)) := by
  let x : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeLeft
  let y : affine (A := k) (R ⊗[k] R) ⟶ affine (A := k) R := affineMap Algebra.TensorProduct.includeRight
  have h := congrArg (coordinates R) (mul_inv_rev x y)
  rw [coordinates_inv, coordinates_mul, coordinates_mul, coordinates_inv, coordinates_inv] at h
  simp only [x, y, coordinates_affineMap] at h
  change ((Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight).comp
      (comultiplication (A := k) R)).comp (coinverse (A := k) R) =
    (Algebra.TensorProduct.productMap
      ((Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).comp (coinverse (A := k) R))
      ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R).comp (coinverse (A := k) R))).comp
        (comultiplication (A := k) R) at h
  have hu : Algebra.TensorProduct.productMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)
      Algebra.TensorProduct.includeRight = AlgHom.id k (R ⊗[k] R) := by ext a <;> simp
  rw [hu, AlgHom.id_comp] at h
  have ht : Algebra.TensorProduct.productMap
      ((Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).comp (coinverse (A := k) R))
      ((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R).comp (coinverse (A := k) R)) =
      (Algebra.TensorProduct.comm k R R).toAlgHom.comp
        (Algebra.TensorProduct.map (coinverse (A := k) R) (coinverse (A := k) R)) := by
    ext a <;> simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [ht, AlgHom.comp_assoc] at h
  exact h

end LocalDensityMass.AffineGroupCoalgebra
