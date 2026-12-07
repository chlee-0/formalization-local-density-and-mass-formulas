import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentClosedEmbeddingBasic
import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower

/-! Universal rational unipotence constructs a closed unitriangular
group embedding for every affine finite-type group over ANY field. The same
finite coordinate coaction, quotient flags and old coordinate factor are used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left] [LocallyOfFiniteType E.hom]
local instance unipotentCoordinateGroupTailOptionalTail : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)) :=
  AffineCoordinateModel.coordinateGroup k E
local instance unipotentCoordinateFiniteTailOptionalTail : Algebra.FiniteType k (NaiveOrthogonal.globalRing E) :=
  AffineCoordinateModel.coordinateFinite k E
local instance unipotentSelfGroupOptionalTail : GrpObj (AffineEtaleReduction.affine (A := k) (k ⊗[k] NaiveOrthogonal.globalRing E)) :=
  LeftTensorGroup.groupObject (k := k) _ k

/-- In characteristic two, universal rational unipotence derives all-scheme two-group point groups through the constructed embedding. -/
theorem schemePoints_isTwoGroup_of_unipotent [CharP k 2] (hE : IsUnipotent E)
    (X : Over (NaiveOrthogonal.Base (A := k))) : IsPGroup 2 (X ⟶ E) :=
  points_isTwoGroup_of_unitriangular E (closed_unitriangular_embedding_of_unipotent k E hE) X
end LocalDensityMass.SchemeLinear
