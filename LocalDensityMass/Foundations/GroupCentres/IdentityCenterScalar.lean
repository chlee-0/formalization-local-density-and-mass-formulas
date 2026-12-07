import LocalDensityMass.Foundations.GroupCentres.AffineCenterScalar
import LocalDensityMass.Foundations.GroupCentres.IdentityGeometricCenterFactor
import LocalDensityMass.Foundations.GroupCentres.CenterScalarDimension

/-! Same U⁰ whole centre after scalar extension, without reduction. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance centreScalarGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance centreScalarAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance centreScalarCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _
local instance centreScalarReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm
local instance centreScalarFinite : LocallyOfFiniteType
    (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance
local instance centreScalarRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) :=
  ComponentAffine.globalFiniteType _
variable (K : Type u) [Field K] [Algebra κ K]

local instance centreScalarLiteralGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.identityGeometricCoordinateRing D m hm K)) :=
  L.identityGeometricCoordinateGroup D m hm K

/-- Whole residue field centre scalar extension equals the centre of
same scalar group. No reducedness/base-change certificate is received. -/
def identityCenterScalarTensorIso :
    L.identityGeometricCenterObject D m hm K ≅ AffineEtaleReduction.affine (A := K)
      (K ⊗[κ] AffineGroupCenter.Ring (k := κ)
        (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineCenter.centerScalarTensorIso (L.reducedKernelIdentityObject D m hm) K

def identityCenterScalarIso :
    L.identityGeometricCenterObject D m hm K ≅
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityCenterObject D m hm) :=
  AffineCenter.centerScalarIso (L.reducedKernelIdentityObject D m hm) K

/-- The whole tensor-centre comparison retains its inclusion
into same scalar U⁰ coordinate group. -/
theorem identityCenterScalarTensorIso_triangle :
    (L.identityCenterScalarTensorIso D m hm K).inv ≫
      AffineGroupCenter.inclusion (k := K) (L.identityGeometricCoordinateRing D m hm K) =
        AffineEtaleReduction.affineMap (CenterScalarBaseChange.extendedQuotient (k := κ)
          (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) K) :=
  AffineCenter.centerScalarTensorIso_triangle (L.reducedKernelIdentityObject D m hm) K

/-- The whole centre dimension is unchanged by ANY field extension;
neither whole centre is asserted reduced or smooth. -/
theorem identityGeometricCenter_dimension :
    topologicalKrullDim (L.identityGeometricCenterObject D m hm K).left =
      topologicalKrullDim (L.identityCenterObject D m hm).left :=
  AffineCenter.geometricCenter_dimension (L.reducedKernelIdentityObject D m hm) K

end LocalDensityMass.BasedLattice
