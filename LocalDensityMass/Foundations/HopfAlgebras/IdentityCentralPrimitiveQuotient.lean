import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryPrimitiveQuotient
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralFirstPrimitive
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveGaCoordinateInjection
import LocalDensityMass.Foundations.FlatDescent.AffineRegularFunctionDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryQuotientAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance elementaryQuotientAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryQuotientAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance quotientPrimitiveSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance quotientPrimitiveSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance quotientPrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance quotientPrimitiveSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance quotientPrimitiveSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance quotientPrimitiveOwnReducedScheme : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance quotientPrimitiveOwnReducedGamma : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance
local instance quotientPrimitiveOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (L.identityCentralElementaryGamma D m hm)) := by
  letI := L.identityCentralElementary_connected D m hm
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

local instance quotientPrimitiveSourceFT : LocallyOfFiniteType
    (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance quotientPrimitiveGaFT : LocallyOfFiniteType (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_finiteType κ
local instance quotientPrimitiveGaSmooth : Smooth (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_smooth κ

variable (r : L.identityCentralPrimitives D m hm) (hr : r ≠ 0)
local instance quotientPrimitiveMapGroup : IsMonHom (L.identityCentralPrimitiveMap D m hm r.1) :=
  L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2

include hr

/-- The Ga map has injective whole coefficients, not merely nonzero scalar values. -/
theorem identityCentralPrimitiveMap_coordinates_injective :
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring κ)
      (L.identityCentralElementaryObject D m hm) (L.identityCentralPrimitiveMap D m hm r.1)) :=
  AffineCenter.centralPrimitiveMap_coordinates_injective (L.reducedKernelIdentityObject D m hm) r hr

/-- Nonzero primitive gives a faithfully flat Ga quotient of same E.
Smoothness of this map or reducedness of its whole kernel is not asserted. -/
theorem identityCentralPrimitiveMap_flat_surjective :
    Flat (L.identityCentralPrimitiveMap D m hm r.1).left ∧
      Surjective (L.identityCentralPrimitiveMap D m hm r.1).left :=
  AffineCenter.centralPrimitiveMap_flat_surjective (L.reducedKernelIdentityObject D m hm) r hr

theorem identityCentralPrimitiveMap_coordinates_faithfullyFlat :
    (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring κ)
      (L.identityCentralElementaryObject D m hm)
      (L.identityCentralPrimitiveMap D m hm r.1)).toRingHom.FaithfullyFlat :=
  AffineCenter.centralPrimitiveMap_coordinates_faithfullyFlat (L.reducedKernelIdentityObject D m hm) r hr

theorem identityCentralPrimitiveMap_gamma_faithfullyFlat :
    (NaiveOrthogonal.globalPullback (L.identityCentralPrimitiveMap D m hm r.1)).toRingHom.FaithfullyFlat :=
  AffineCenter.centralPrimitiveMap_gamma_faithfullyFlat (L.reducedKernelIdentityObject D m hm) r hr

/-- Every field change keeps the quotient Flat+Surjective. No algebraicity premise. -/
theorem identityCentralPrimitiveMap_field_flat_surjective
    (K : Type u) [Field K] [Algebra κ K] :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityCentralPrimitiveMap D m hm r.1)).left ∧
    Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.identityCentralPrimitiveMap D m hm r.1)).left :=
  AffineCenter.centralPrimitiveMap_field_flat_surjective (L.reducedKernelIdentityObject D m hm) r hr K
end LocalDensityMass.BasedLattice
