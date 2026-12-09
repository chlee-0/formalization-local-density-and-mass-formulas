import LocalDensityMass.Geometry.Smoothening.RightInvariantAffineHopf
import LocalDensityMass.Geometry.Smoothening.AffineHopfRepresentation
import LocalDensityMass.Foundations.HopfAlgebras.RightInvariantAffineComultiplication
import LocalDensityMass.Geometry.Smoothening.AffineHopfSubalgebraBasic

/-! The same invariant affine candidate represents a group on every
scheme test. These constructions assert no fppf quotient properties. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  [IsAffine G.left] [IsAffine H.left] (j : H ⟶ G) [IsMonHom j]
  (hN : ∀ X : Over (NaiveOrthogonal.Base (A := k)), (GroupSchemeKernel.pointHom j X).range.Normal)
local instance schemeCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G
include hN

/-- Whole counit left of the same invariant algebra. -/
theorem counit_left : (Algebra.TensorProduct.productMap (ComponentAlgebra.pointOne (T := invariants j) (unitAlgebra j)) (AlgHom.id k (invariants j))).comp (comultiplication j hN) = AlgHom.id k (invariants j) :=
  AffineHopfSubalgebra.counit_left (invariants j) (comultiplication j hN) (unitAlgebra j) (comultiplication_coordinates j hN) (unitAlgebra_coordinates j)

/-- Whole counit right of the same invariant algebra. -/
theorem counit_right : (Algebra.TensorProduct.productMap (AlgHom.id k (invariants j)) (ComponentAlgebra.pointOne (T := invariants j) (unitAlgebra j))).comp (comultiplication j hN) = AlgHom.id k (invariants j) :=
  AffineHopfSubalgebra.counit_right (invariants j) (comultiplication j hN) (unitAlgebra j) (comultiplication_coordinates j hN) (unitAlgebra_coordinates j)

/-- Whole antipode left of the same invariant algebra. -/
theorem antipode_left : (Algebra.TensorProduct.productMap (inverseAlgebra j hN) (AlgHom.id k (invariants j))).comp (comultiplication j hN) = ComponentAlgebra.pointOne (T := invariants j) (unitAlgebra j) :=
  AffineHopfSubalgebra.antipode_left (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (comultiplication_coordinates j hN) (unitAlgebra_coordinates j) (inverseAlgebra_ambient j hN)

/-- Whole antipode right of the same invariant algebra. -/
theorem antipode_right : (Algebra.TensorProduct.productMap (AlgHom.id k (invariants j)) (inverseAlgebra j hN)).comp (comultiplication j hN) = ComponentAlgebra.pointOne (T := invariants j) (unitAlgebra j) :=
  AffineHopfSubalgebra.antipode_right (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (comultiplication_coordinates j hN) (unitAlgebra_coordinates j) (inverseAlgebra_ambient j hN)

/-- Whole coassociativity of the same invariant algebra. -/
theorem coassociativity : (Algebra.TensorProduct.map (comultiplication j hN) (AlgHom.id k (invariants j))).comp (comultiplication j hN) =
      (Algebra.TensorProduct.assoc k k k (invariants j) (invariants j) (invariants j)).symm.toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k (invariants j)) (comultiplication j hN)).comp (comultiplication j hN)) :=
  AffineHopfSubalgebra.coassociativity (invariants j) (comultiplication j hN) (comultiplication_coordinates j hN)

/-- All receiving-algebra groups from the constructed Hopf operations. -/
def algebraPointGroup (T : Type u) [CommRing T] [Algebra k T] : Group (invariants j →ₐ[k] T) :=
  AffineHopfRepresentation.algebraPointGroup (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN) T

/-- Group on same Spec(B), using internally proved whole Hopf laws. -/
def group : GrpObj (object j) := AffineHopfRepresentation.group (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN)

/-- All scheme test coordinate groups retain same operations. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := group j hN
    letI := algebraPointGroup j hN (NaiveOrthogonal.globalRing X)
    (X ⟶ object j) ≃* (invariants j →ₐ[k] NaiveOrthogonal.globalRing X) :=
  AffineHopfRepresentation.schemePointsMulEquiv (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN) X

theorem group_multiplication_tensor : letI := group j hN
    ComponentAffine.tensorComparison (invariants j) ≫ μ[object j] =
      AffineEtaleReduction.affineMap (comultiplication j hN) :=
  AffineHopfRepresentation.group_multiplication_tensor (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN)

theorem group_unit : letI := group j hN
    (η[object j]).left = Spec.map (CommRingCat.ofHom (unitAlgebra j).toRingHom) :=
  AffineHopfRepresentation.group_unit (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN)

theorem group_inverse : letI := group j hN; ι[object j] = inverse j hN :=
  AffineHopfRepresentation.group_inverse (invariants j) (comultiplication j hN) (unitAlgebra j) (inverseAlgebra j hN) (counit_left j hN) (counit_right j hN) (antipode_left j hN) (coassociativity j hN)

/-- The projection is a group map on same objects. -/
theorem projection_isMonHom : letI := group j hN; IsMonHom (projection j) := by
  letI := group j hN
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (invariants j)) := group j hN
  have hval : IsMonHom (AffineEtaleReduction.affineMap (invariants j).val) :=
    ComponentAffine.isMonHom_from_coordinates (invariants j).val (unitAlgebra j) (comultiplication j hN)
      (group_unit j hN) (group_multiplication_tensor j hN)
      (unitAlgebra_coordinates j).symm (comultiplication_coordinates j hN).symm
  have hiso : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  rw [projection_expression]
  exact @CategoryTheory.instIsMonHomComp _ _ _ G
    (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) (object j) _ _ _
    (ComponentAffine.globalIso G).hom (AffineEtaleReduction.affineMap (invariants j).val) hiso hval
end LocalDensityMass.RightInvariantAffine
