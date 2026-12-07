import LocalDensityMass.Foundations.GroupCentres.AffineCenterPositivity
import LocalDensityMass.Foundations.GroupCentres.IdentityCenterScalar
import LocalDensityMass.Foundations.GroupCentres.CenterScalarDimension
import LocalDensityMass.Foundations.GroupCentres.ZeroCenterCommutator
import LocalDensityMass.Foundations.Unipotence.IdentityUniformNilpotence

/-! Closure-field commutator constancy in the whole-centre dimension-zero branch. -/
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
local instance constancyGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance constancyAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance constancyCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _
local instance constancyReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm
local instance constancyFinite : LocallyOfFiniteType
    (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance
local instance constancyRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm)) :=
  ComponentAffine.globalFiniteType _
local instance constancyClosureObjectGroup : GrpObj
    (L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)) :=
  L.identityGeometricCoordinateGroup D m hm (AlgebraicClosure κ)
local instance constancyClosureLiteralGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (L.identityGeometricCoordinateRing D m hm (AlgebraicClosure κ))) :=
  L.identityGeometricCoordinateGroup D m hm (AlgebraicClosure κ)

/-- closure-field scalar coordinates are connected through both identity and Gamma pullback isomorphisms. -/
theorem identityGeometricClosure_connected :
    ConnectedSpace (L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)).left := by
  let i := LeftTensorGroup.iso (k := κ) (L.reducedKernelIdentityRing D m hm) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm)).left :=
    L.reducedKernelIdentity_geometricallyConnected D m hm
  letI : ConnectedSpace
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.reducedKernelIdentityObject D m hm)).left :=
    i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous
  let e := L.identityGeometricCoordinateIso D m hm (AlgebraicClosure κ)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

local instance ownClosureConnected : ConnectedSpace
    (L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)).left :=
  L.identityGeometricClosure_connected D m hm
local instance ownClosureSpectrumConnected : ConnectedSpace
    (PrimeSpectrum (L.identityGeometricCoordinateRing D m hm (AlgebraicClosure κ))) :=
  L.identityGeometricClosure_connected D m hm
local instance ownClosureReduced : IsReduced
    (L.identityGeometricCoordinateRing D m hm (AlgebraicClosure κ)) :=
  L.identityGeometricCoordinate_reduced D m hm _
local instance ownClosureFinite : Algebra.FiniteType (AlgebraicClosure κ)
    (L.identityGeometricCoordinateRing D m hm (AlgebraicClosure κ)) := inferInstance

/-- Whole-centre dimension0 forces the scalar factor to be unit;
no centre reducedness or scalar-dimension certificate is supplied. -/
theorem identityGeometricCenterFactor_eq_one
    (hd : topologicalKrullDim (L.identityCenterObject D m hm).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
      L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ))
    (h : ∀ (p q : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    letI := AffineGroupCenter.groupObject (k := AlgebraicClosure κ)
      (L.identityGeometricCoordinateRing D m hm (AlgebraicClosure κ))
    L.identityGeometricCommutatorCenterFactor D m hm (AlgebraicClosure κ) a h = 1 :=
  AffineCenter.geometricCenterFactor_eq_one (L.reducedKernelIdentityObject D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hd a h

theorem identityGeometricFamily_eq_one
    (hd : topologicalKrullDim (L.identityCenterObject D m hm).left = 0)
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
      L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ))
    (h : ∀ (p q : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    GroupCommutatorFamily.family
      (L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)) a = 1 :=
  AffineCenter.geometricFamily_eq_one (L.reducedKernelIdentityObject D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hd a h

/-- Second upper centre stabilizes in the dimension-zero case. -/
theorem identityGeometric_second_upper_le_first
    (hd : topologicalKrullDim (L.identityCenterObject D m hm).left = 0) :
    Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)) 2 ≤
    Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)) 1 :=
  AffineCenter.geometric_second_upper_le_first (L.reducedKernelIdentityObject D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hd

/-- The common bound from closed embedding transfers through both point equivalences, not a supplied geometric nilpotence certificate. -/
theorem identityGeometric_uniform_upper :
    ∃ N : ℕ, Subgroup.upperCentralSeries
      (𝟙_ (Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) ⟶
        L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)) N = ⊤ :=
  AffineCenter.geometric_uniform_upper (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)

/-- The dimension-zero assumption makes the same scalar U⁰ isomorphic
to its whole centre by both inverse maps. -/
def identityGeometricWholeCenterIso
    (hd : topologicalKrullDim (L.identityCenterObject D m hm).left = 0) :
    L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ) ≅
      L.identityGeometricCenterObject D m hm (AlgebraicClosure κ) :=
  AffineCenter.geometricWholeCenterIso (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hd

/-- Whole scalar group dimension via its rational counit and local scalar dimension. No dimension-preservation certificate is received. -/
theorem identityGeometricClosure_dimension :
    topologicalKrullDim (L.identityGeometricCoordinateObject D m hm (AlgebraicClosure κ)).left =
      topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left :=
  AffineCenter.geometricClosure_dimension (L.reducedKernelIdentityObject D m hm)

/-- Finite whole centre forces dimension0 of same base-field U⁰. -/
theorem identity_dim_zero_of_center_dim_zero
    (hd : topologicalKrullDim (L.identityCenterObject D m hm).left = 0) :
    topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left = 0 :=
  AffineCenter.dim_zero_of_center_dim_zero (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hd

/-- The positive-dimensional induction branch has positive-dimensional
whole centre. No smoothness or reducedness of that centre is assumed. -/
theorem identityCenter_positive_dimension
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    0 < topologicalKrullDim (L.identityCenterObject D m hm).left :=
  AffineCenter.center_positive_dimension (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

/-- Reduced connected smooth commutative unipotent CENTRAL subgroup C
has positive dimension in the same positive-dimensional branch. -/
theorem identityConnectedCenter_positive_dimension
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    0 < topologicalKrullDim (L.identityConnectedCenterObject D m hm).left :=
  AffineCenter.connectedCenter_positive_dimension (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

end LocalDensityMass.BasedLattice
