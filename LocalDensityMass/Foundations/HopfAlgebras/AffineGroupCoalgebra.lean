import LocalDensityMass.Foundations.Representations.AffineRegularPointRepresentation
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAlgebraPointGroup
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity

/-! Entire coalgebra laws extracted from an affine group, over the
base ring. No point-detection or reducedness hypothesis is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.AffineGroupCoalgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]

/-- The whole right counit equation, on every coordinate. -/
theorem right_counit :
    (Algebra.TensorProduct.productMap (AlgHom.id k R)
      ((Algebra.ofId k R).comp (counit (A := k) R))).comp
        (comultiplication (A := k) R) = AlgHom.id k R := by
  have h := coordinates_mul R (𝟙 (affine (A := k) R))
    (1 : affine (A := k) R ⟶ affine (A := k) R)
  rw [mul_one,coordinates_id,coordinates_one] at h
  exact h.symm

/-- Associativity in the entire coordinate point group over every algebra. -/
theorem coordinate_product_assoc {T : Type u} [CommRing T] [Algebra k T]
    (f g h : R →ₐ[k] T) :
    ComponentAlgebra.pointMul (comultiplication (A := k) R)
      (ComponentAlgebra.pointMul (comultiplication (A := k) R) f g) h =
    ComponentAlgebra.pointMul (comultiplication (A := k) R) f
      (ComponentAlgebra.pointMul (comultiplication (A := k) R) g h) := by
  let x : affine (A := k) T ⟶ affine (A := k) R := affineMap f
  let y : affine (A := k) T ⟶ affine (A := k) R := affineMap g
  let z : affine (A := k) T ⟶ affine (A := k) R := affineMap h
  have he := congrArg (coordinates R) (mul_assoc x y z)
  change coordinates R ((affineMap f * affineMap g) * affineMap h) =
    coordinates R (affineMap f * (affineMap g * affineMap h)) at he
  have hp (a b : R →ₐ[k] T) :
      Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.productMap a b := by
    ext x <;> simp
  simpa only [coordinates_mul,coordinates_affineMap,hp,ComponentAlgebra.pointMul] using he

omit [GrpObj (affine (A := k) R)] in
/-- All three universal tensor projections retain their whole coefficients. -/
theorem universal_triple :
    Algebra.TensorProduct.productMap (R := k) (A := R ⊗[k] R) (B := R)
      (S := (R ⊗[k] R) ⊗[k] R)
      (Algebra.TensorProduct.productMap (R := k) (A := R) (B := R)
        (S := (R ⊗[k] R) ⊗[k] R)
        (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
        (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight))
      Algebra.TensorProduct.includeRight = AlgHom.id k ((R ⊗[k] R) ⊗[k] R) := by
  ext x <;> simp only [AlgHom.comp_apply,AlgHom.restrictScalars_apply,AlgHom.id_apply,
    Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.productMap_apply_tmul,map_one,mul_one,one_mul]

/-- Categorical associativity gives the full tensor associator equation. -/
theorem coassociativity :
    (Algebra.TensorProduct.map (comultiplication (A := k) R) (AlgHom.id k R)).comp
      (comultiplication (A := k) R) =
    (Algebra.TensorProduct.assoc k k k R R R).symm.toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k R) (comultiplication (A := k) R)).comp
        (comultiplication (A := k) R)) := by
  let f : R →ₐ[k] (R ⊗[k] R) ⊗[k] R :=
    Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let g : R →ₐ[k] (R ⊗[k] R) ⊗[k] R :=
    Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let h : R →ₐ[k] (R ⊗[k] R) ⊗[k] R := Algebra.TensorProduct.includeRight
  have he := coordinate_product_assoc (k := k) R (T := (R ⊗[k] R) ⊗[k] R) f g h
  unfold ComponentAlgebra.pointMul at he
  rw [ComponentAlgebra.productMap_leftIterate (k := k) (B := R) (T := (R ⊗[k] R) ⊗[k] R)
      (comultiplication (A := k) R) f g h,
    ComponentAlgebra.productMap_rightIterate (k := k) (B := R) (T := (R ⊗[k] R) ⊗[k] R)
      (comultiplication (A := k) R) f g h] at he
  have hu : Algebra.TensorProduct.productMap (R := k) (A := R ⊗[k] R) (B := R)
      (S := (R ⊗[k] R) ⊗[k] R) (Algebra.TensorProduct.productMap f g) h =
      AlgHom.id k ((R ⊗[k] R) ⊗[k] R) := universal_triple (k := k) R
  rw [hu] at he
  simpa only [AlgHom.id_comp,AlgHom.comp_assoc] using he
end LocalDensityMass.AffineGroupCoalgebra
