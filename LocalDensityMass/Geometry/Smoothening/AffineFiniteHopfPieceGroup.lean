import LocalDensityMass.Geometry.Smoothening.AffineFiniteHopfPiece
import LocalDensityMass.Geometry.Smoothening.AffineHopfRepresentation
import LocalDensityMass.Geometry.Smoothening.AffineHopfSubalgebraBasic

/-! Represented GROUPS of the constructed finite Hopf pieces, and their
group projections. No quotient or flatness certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.AffineFiniteHopfPiece
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (s : Finset R)

theorem counit_left :
    (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := algebra (k := k) R s) (epsilon (k := k) R s))
      (AlgHom.id k (algebra (k := k) R s))).comp (delta (k := k) R s) = AlgHom.id k (algebra (k := k) R s) :=
  AffineHopfSubalgebra.counit_left _ _ _ (delta_coordinates (k := k) R s) rfl
theorem counit_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (algebra (k := k) R s))
      (ComponentAlgebra.pointOne (T := algebra (k := k) R s) (epsilon (k := k) R s))).comp (delta (k := k) R s) =
        AlgHom.id k (algebra (k := k) R s) :=
  AffineHopfSubalgebra.counit_right _ _ _ (delta_coordinates (k := k) R s) rfl
theorem antipode_left :
    (Algebra.TensorProduct.productMap (inverse (k := k) R s) (AlgHom.id k (algebra (k := k) R s))).comp (delta (k := k) R s) =
      ComponentAlgebra.pointOne (T := algebra (k := k) R s) (epsilon (k := k) R s) :=
  AffineHopfSubalgebra.antipode_left _ _ _ _ (delta_coordinates (k := k) R s) rfl (inverse_coordinates (k := k) R s)
theorem antipode_right :
    (Algebra.TensorProduct.productMap (AlgHom.id k (algebra (k := k) R s)) (inverse (k := k) R s)).comp (delta (k := k) R s) =
      ComponentAlgebra.pointOne (T := algebra (k := k) R s) (epsilon (k := k) R s) :=
  AffineHopfSubalgebra.antipode_right _ _ _ _ (delta_coordinates (k := k) R s) rfl (inverse_coordinates (k := k) R s)
theorem coassociativity :
    (Algebra.TensorProduct.map (delta (k := k) R s) (AlgHom.id k (algebra (k := k) R s))).comp (delta (k := k) R s) =
      (Algebra.TensorProduct.assoc k k k (algebra (k := k) R s) (algebra (k := k) R s) (algebra (k := k) R s)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (algebra (k := k) R s)) (delta (k := k) R s)).comp (delta (k := k) R s)) :=
  AffineHopfSubalgebra.coassociativity _ _ (delta_coordinates (k := k) R s)

def group : GrpObj (affine (A := k) (algebra (k := k) R s)) :=
  AffineHopfRepresentation.group _ (delta (k := k) R s) (epsilon (k := k) R s) (inverse (k := k) R s)
    (counit_left (k := k) R s) (counit_right (k := k) R s) (antipode_left (k := k) R s) (coassociativity (k := k) R s)

theorem group_unit :
    letI := group (k := k) R s
    (η[affine (A := k) (algebra (k := k) R s)]).left = Spec.map (CommRingCat.ofHom (epsilon (k := k) R s).toRingHom) :=
  AffineHopfRepresentation.group_unit (algebra (k := k) R s) (delta (k := k) R s) (epsilon (k := k) R s) (inverse (k := k) R s)
    (counit_left (k := k) R s) (counit_right (k := k) R s) (antipode_left (k := k) R s) (coassociativity (k := k) R s)
theorem group_multiplication_tensor :
    letI := group (k := k) R s
    ComponentAffine.tensorComparison (algebra (k := k) R s) ≫ μ[affine (A := k) (algebra (k := k) R s)] =
      affineMap (delta (k := k) R s) := AffineHopfRepresentation.group_multiplication_tensor (algebra (k := k) R s) (delta (k := k) R s) (epsilon (k := k) R s) (inverse (k := k) R s)
    (counit_left (k := k) R s) (counit_right (k := k) R s) (antipode_left (k := k) R s) (coassociativity (k := k) R s)
theorem group_inverse :
    letI := group (k := k) R s
    ι[affine (A := k) (algebra (k := k) R s)] = affineMap (inverse (k := k) R s) :=
  AffineHopfRepresentation.group_inverse (algebra (k := k) R s) (delta (k := k) R s) (epsilon (k := k) R s) (inverse (k := k) R s)
    (counit_left (k := k) R s) (counit_right (k := k) R s) (antipode_left (k := k) R s) (coassociativity (k := k) R s)

/-- Finite-type affine group; ambient finite type is not required. -/
theorem geometry : IsAffine (affine (A := k) (algebra (k := k) R s)).left ∧
    LocallyOfFiniteType (affine (A := k) (algebra (k := k) R s)).hom := by
  letI := finiteType (k := k) R s
  refine ⟨inferInstanceAs (IsAffine (Spec _)), ?_⟩
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Literal coefficient inclusion gives a genuine GROUP projection to the finite piece. -/
theorem projection_isMonHom :
    letI := group (k := k) R s
    IsMonHom (affineMap (algebra (k := k) R s).val) := by
  letI := group (k := k) R s
  exact ComponentAffine.isMonHom_from_coordinates _ (epsilon (k := k) R s) (delta (k := k) R s)
    (group_unit (k := k) R s) (group_multiplication_tensor (k := k) R s) rfl (delta_coordinates (k := k) R s).symm

end LocalDensityMass.AffineFiniteHopfPiece
