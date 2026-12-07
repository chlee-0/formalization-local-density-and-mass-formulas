import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerPositivity
import LocalDensityMass.Invariants.IdentityCentralPowerExponent
import LocalDensityMass.Foundations.GroupSchemes.IdentityGeometricConstancy
import LocalDensityMass.Geometry.Kernel.IdentityComponent.PowerKernelPositiveDimension

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryPositiveAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryPositiveAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance elementaryPositiveAmbientSmooth : Smooth (L.reducedKernelIdentityObject D m hm).hom :=
  L.reducedKernelIdentity_smooth D m hm
local instance positiveTwoGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance positiveTwoCenterGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm
local instance positiveTwoCenterComm : IsCommMonObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenter_isCommMonObj D m hm
local instance positiveTwoWholeGroup : GrpObj (L.identityCentralTwoKernelObject D m hm) :=
  L.identityCentralTwoKernelGroup D m hm
local instance positiveTwoWholeAffine : IsAffine (L.identityCentralTwoKernelObject D m hm).left :=
  (L.identityCentralTwoKernel_geometry D m hm).1
local instance positiveTwoWholeFinite : LocallyOfFiniteType (L.identityCentralTwoKernelObject D m hm).hom :=
  (L.identityCentralTwoKernel_geometry D m hm).2

local instance positiveTwoCenterAffine : IsAffine (L.identityConnectedCenterObject D m hm).left :=
  (L.identityConnectedCenter_geometry D m hm).1
local instance positiveTwoCenterFinite : LocallyOfFiniteType (L.identityConnectedCenterObject D m hm).hom :=
  (L.identityConnectedCenter_geometry D m hm).2.1
local instance positiveTwoCenterReduced : IsReduced (L.identityConnectedCenterObject D m hm).left :=
  (L.identityConnectedCenter_geometry D m hm).2.2
local instance positiveTwoCenterConnected : ConnectedSpace (L.identityConnectedCenterObject D m hm).left :=
  L.identityConnectedCenter_connected D m hm

/-- positive-dimensional central C and common finite exponent force
STRICT positive dimension of its whole square kernel. -/
theorem identityCentralTwoKernel_positive_dimension
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    0 < topologicalKrullDim (L.identityCentralTwoKernelObject D m hm).left :=
  AffineCenter.centralTwoKernel_positive_dimension (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

/-- The justified reduced identity subgroup is therefore nontrivial
and positive-dimensional. No subgroup-size or exponent certificate is supplied. -/
theorem identityCentralElementary_positive_dimension
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    0 < topologicalKrullDim (L.identityCentralElementaryObject D m hm).left :=
  AffineCenter.centralElementary_positive_dimension (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

local instance positiveTwoElementaryGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance positiveTwoElementaryComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance positiveTwoElementaryAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance positiveTwoElementaryFinite : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance positiveTwoElementaryReduced : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance positiveTwoElementaryConnected : ConnectedSpace (L.identityCentralElementaryObject D m hm).left :=
  L.identityCentralElementary_connected D m hm

/-- Scheme-theoretic nontriviality, not merely an unspecified field point. -/
theorem identityCentralElementary_identity_ne_one
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    (𝟙 (L.identityCentralElementaryObject D m hm)) ≠ 1 :=
  AffineCenter.centralElementary_identity_ne_one (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU
end LocalDensityMass.BasedLattice
