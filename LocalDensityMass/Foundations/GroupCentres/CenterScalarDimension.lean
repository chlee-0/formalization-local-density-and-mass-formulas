import LocalDensityMass.Foundations.GroupCentres.CenterScalarBaseChange
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup

/-! Dimension of the whole centre under field scalar extension.
The group point supplies the rational anchor. No smoothness,
reducedness, finite-point or dimension-preservation certificate is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.CenterScalarDimension
universe u
open AffineEtaleReduction CenterScalarBaseChange
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] [Algebra.FiniteType k R]
  (K : Type u) [Field K] [Algebra k K]
local instance originalCenterGroup : GrpObj (affine (A := k) (Initial (k := k) R)) :=
  AffineGroupCenter.groupObject (k := k) R
local instance originalCenterFinite : Algebra.FiniteType k (Initial (k := k) R) := inferInstance
local instance extendedCenterGroup : GrpObj (affine (A := K) (Extended (k := k) R K)) :=
  LeftTensorGroup.groupObject (k := k) (Initial (k := k) R) K
local instance extendedCenterFinite : Algebra.FiniteType K (Extended (k := k) R K) := inferInstance
local instance scalarGroupForDimension : GrpObj (affine (A := K) (Scalar (k := k) R K)) :=
  LeftTensorGroup.groupObject (k := k) R K

/-- The whole scalar centre algebra has its dimension. -/
theorem extended_krullDim :
    ringKrullDim (Extended (k := k) R K) = ringKrullDim (Initial (k := k) R) := by
  let ε := AffineEtaleReduction.counit (A := k) (Initial (k := k) R)
  exact (AffineEtaleReduction.krullDim_eq_rationalPoint (Extended (k := k) R K)
    (IdentityDifferential.tensorCounit (Initial (k := k) R) ε K)).trans
      ((RationalPointScalarDimension.localKrullDim (E := K) ε).trans
        (AffineEtaleReduction.krullDim_eq_unit (Initial (k := k) R)).symm)

/-- The whole-centre algebra isomorphism supplies the scalar
centre dimension,including all infinitesimal structure. -/
theorem krullDim :
    ringKrullDim (CoordinateAlgebra (k := k) R K) = ringKrullDim (Initial (k := k) R) :=
  (ringKrullDim_eq_of_ringEquiv (CenterScalarBaseChange.algebraIso (k := k) R K).toRingEquiv).trans
    (extended_krullDim (k := k) R K)

end LocalDensityMass.CenterScalarDimension
