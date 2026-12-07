import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementarySkewModule
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusSkewModule
import LocalDensityMass.Geometry.Components.RationalDescent.IdentityCentralPrimitiveFrobenius
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerPositive
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.Representations.IdentityCentralPrimitiveCharacters
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryPrimitiveSkewModuleAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryPrimitiveSkewModuleAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryPrimitiveSkewModuleAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance skewSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance skewSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance skewCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance skewSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance skewSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance skewOwnReducedScheme : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance skewOwnReducedGamma : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance
local instance skewOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (L.identityCentralElementaryGamma D m hm)) := by
  letI := L.identityCentralElementary_connected D m hm
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

/-- Skew ring, with its coefficient Frobenius action. -/
abbrev identityCentralFrobeniusSkewRing := SkewPolynomial κ

def identityCentralPrimitiveSkewModule :
    Module (SkewPolynomial κ)
      (L.identityCentralPrimitives D m hm) :=
  AffineCenter.centralPrimitiveSkewModule (L.reducedKernelIdentityObject D m hm)

theorem identityCentralPrimitiveSkew_constant (c : κ)
    (r : L.identityCentralPrimitives D m hm) :
    letI := L.identityCentralPrimitiveSkewModule D m hm
    (SkewPolynomial.C c) • r = c • r :=
  AffineCenter.centralPrimitiveSkew_constant (L.reducedKernelIdentityObject D m hm) c r

theorem identityCentralPrimitiveSkew_variable
    (r : L.identityCentralPrimitives D m hm) :
    letI := L.identityCentralPrimitiveSkewModule D m hm
    (SkewPolynomial.X : SkewPolynomial κ) • r =
      L.identityCentralPrimitiveFrobenius D m hm r :=
  AffineCenter.centralPrimitiveSkew_variable (L.reducedKernelIdentityObject D m hm) r

theorem identityCentralPrimitiveSkew_whole
    (p : SkewPolynomial κ) (r : L.identityCentralPrimitives D m hm) :
    letI := L.identityCentralPrimitiveSkewModule D m hm
    p • r = L.identityCentralPrimitiveFiniteAction D m hm
      (PrimitiveFrobeniusSkewModule.coefficients κ p) r :=
  AffineCenter.centralPrimitiveSkew_whole (L.reducedKernelIdentityObject D m hm) p r

theorem identityCentralPrimitiveSkew_eq_zero_iff
    (p : SkewPolynomial κ) (r : L.identityCentralPrimitives D m hm) :
    letI := L.identityCentralPrimitiveSkewModule D m hm
    p • r = 0 ↔ p = 0 ∨ r = 0 :=
  AffineCenter.centralPrimitiveSkew_eq_zero_iff (L.reducedKernelIdentityObject D m hm) p r

/-- The same primitive module has torsion-freeness, not a supplied premise. -/
theorem identityCentralPrimitiveSkewTorsionFree :
    letI := L.identityCentralPrimitiveSkewModule D m hm
    Module.IsTorsionFree (SkewPolynomial κ) (L.identityCentralPrimitives D m hm) :=
  AffineCenter.centralPrimitiveSkewTorsionFree (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
