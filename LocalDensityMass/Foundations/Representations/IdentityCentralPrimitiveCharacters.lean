import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacters
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerPositive
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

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
local instance elementaryPrimitiveCharactersAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryPrimitiveCharactersAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryPrimitiveCharactersAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance primitiveSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance primitiveSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance primitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance primitiveSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance primitiveSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- E to Ga map, retaining both directions of Gamma isomorphism. -/
def identityCentralPrimitiveMap (r : L.identityCentralElementaryGamma D m hm) :
    L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ :=
  AffineCenter.centralPrimitiveMap (L.reducedKernelIdentityObject D m hm) r

theorem identityCentralPrimitiveMap_isMonHom
    (r : L.identityCentralElementaryGamma D m hm) (hr : Bialgebra.IsPrimitiveElem κ r) :
    IsMonHom (L.identityCentralPrimitiveMap D m hm r) :=
  AffineCenter.centralPrimitiveMap_isMonHom (L.reducedKernelIdentityObject D m hm) r hr

theorem identityCentralPrimitiveMap_value
    (r : L.identityCentralElementaryGamma D m hm)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityCentralElementaryObject D m hm) :
    (AdditiveGroupScheme.schemePointsMulEquiv κ X
      (p ≫ L.identityCentralPrimitiveMap D m hm r)).toAdd =
      (NaiveOrthogonal.affineOverHomEquiv (L.identityCentralElementaryGamma D m hm) X
        (p ≫ (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom)) r :=
  AffineCenter.centralPrimitiveMap_value (L.reducedKernelIdentityObject D m hm) r X p

theorem identityCentralPrimitiveMap_injective :
    Function.Injective (L.identityCentralPrimitiveMap D m hm) :=
  AffineCenter.centralPrimitiveMap_injective (L.reducedKernelIdentityObject D m hm)

/-- Source Gamma isomorphism transports all categorical group morphisms. -/
def identityCentralCharactersGammaEquiv :
    {f : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ // IsMonHom f} ≃
    {f : AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm) ⟶
      AdditiveGroupScheme.object κ // IsMonHom f} :=
  AffineCenter.centralCharactersGammaEquiv (L.reducedKernelIdentityObject D m hm)

/-- Primitive coordinates correspond to all E group maps TO Ga.
No nonzero primitive, classification, Ga-to-E map or subgroup is supplied. -/
def identityCentralPrimitiveCharactersEquiv :
    {r : L.identityCentralElementaryGamma D m hm // Bialgebra.IsPrimitiveElem κ r} ≃
    {f : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ // IsMonHom f} :=
  AffineCenter.centralPrimitiveCharactersEquiv (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
