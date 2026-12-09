import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType

noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineCoordinateModel
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] (E : Over (NaiveOrthogonal.Base (A := k)))
  [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Coordinate group, transported through the Gamma-Spec isomorphism. -/
def coordinateGroup : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  GrpObj.ofIso (ComponentAffine.globalIso E)

/-- Affine finite-type geometry supplies coordinate finite generation. -/
def coordinateFinite : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) :=
  ComponentAffine.globalFiniteType E
attribute [local instance] coordinateGroup coordinateFinite

variable (T : Type u) [CommRing T] [Algebra k T]
/-- True affine coordinates on every receiving algebra, as a group equivalence. -/
def pointCoordinates : (AffineEtaleReduction.affine (A := k) T ⟶ E) ≃*
    (AffineEtaleReduction.affine (A := k) T ⟶
      AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) := by
  letI : IsMonHom (ComponentAffine.globalIso E).hom :=
    CategoryTheory.isMonHom_ofIso (ComponentAffine.globalIso E)
  letI : IsMonHom (ComponentAffine.globalIso E).symm.hom :=
    show IsMonHom (ComponentAffine.globalIso E).inv from inferInstance
  exact ScalarFiber.postIsoPoints (ComponentAffine.globalIso E) (AffineEtaleReduction.affine (A := k) T)

end LocalDensityMass.AffineCoordinateModel
