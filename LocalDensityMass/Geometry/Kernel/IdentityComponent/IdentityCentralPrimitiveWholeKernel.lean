import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralPrimitiveQuotient
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityCentralKernelCharacterExtension
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralFirstPrimitive

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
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
local instance wholePrimitiveSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance wholePrimitiveSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance wholePrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance wholePrimitiveSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance wholePrimitiveSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance wholePrimitiveOwnReducedScheme : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance wholePrimitiveOwnReducedGamma : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance
local instance wholePrimitiveOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (L.identityCentralElementaryGamma D m hm)) := by
  letI := L.identityCentralElementary_connected D m hm
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

local instance wholePrimitiveSourceFT : LocallyOfFiniteType
    (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance wholePrimitiveGaFT : LocallyOfFiniteType (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_finiteType κ
local instance wholePrimitiveGaSmooth : Smooth (AdditiveGroupScheme.object κ).hom :=
  AdditiveGroupScheme.projection_smooth κ

variable (r : L.identityCentralPrimitives D m hm)
local instance wholePrimitiveMapGroup : IsMonHom (L.identityCentralPrimitiveMap D m hm r.1) :=
  L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2

/-- The whole kernel of this primitive character. No reduction. -/
abbrev identityCentralPrimitiveWholeKernel :=
  GroupSchemeKernel.object (L.identityCentralPrimitiveMap D m hm r.1)

local instance wholePrimitiveKernelGroup : GrpObj (L.identityCentralPrimitiveWholeKernel D m hm r) :=
  GroupSchemeKernel.groupObject (L.identityCentralPrimitiveMap D m hm r.1)
local instance wholePrimitiveKernelInclusion : IsMonHom
    (GroupSchemeKernel.inclusion (L.identityCentralPrimitiveMap D m hm r.1)) :=
  GroupSchemeKernel.inclusion_isMonHom _

theorem identityCentralPrimitiveWholeKernel_square :
    IsPullback (GroupSchemeKernel.inclusion (L.identityCentralPrimitiveMap D m hm r.1))
      (CartesianMonoidalCategory.toUnit _) (L.identityCentralPrimitiveMap D m hm r.1)
      η[AdditiveGroupScheme.object κ] := by
  change IsPullback (pullback.fst _ _) (CartesianMonoidalCategory.toUnit _) _ _
  have h := IsPullback.of_hasPullback (L.identityCentralPrimitiveMap D m hm r.1)
    η[AdditiveGroupScheme.object κ]
  simpa only [show pullback.snd (L.identityCentralPrimitiveMap D m hm r.1)
    η[AdditiveGroupScheme.object κ] = CartesianMonoidalCategory.toUnit _ from Subsingleton.elim _ _] using h

theorem identityCentralPrimitiveWholeKernel_geometry :
    IsClosedImmersion (GroupSchemeKernel.inclusion (L.identityCentralPrimitiveMap D m hm r.1)).left ∧
      IsAffine (L.identityCentralPrimitiveWholeKernel D m hm r).left ∧
      LocallyOfFiniteType (L.identityCentralPrimitiveWholeKernel D m hm r).hom :=
  ⟨GroupSchemeKernel.inclusion_closed _,GroupSchemeKernel.geometry _⟩

/-- Every group character on the produced whole kernel extends to same E.
No TOP quotient/kernel/FF/bottom extension/Witt/retraction certificate is supplied. -/
theorem identityCentralPrimitiveWholeKernel_extend (hr : r ≠ 0)
    (φ : L.identityCentralPrimitiveWholeKernel D m hm r ⟶ AdditiveGroupScheme.object κ)
    [IsMonHom φ] :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ GroupSchemeKernel.inclusion (L.identityCentralPrimitiveMap D m hm r.1) ≫ χ = φ := by
  let f := L.identityCentralPrimitiveMap D m hm r.1
  letI := AffineExtensionCoordinates.algebra (AdditiveGroupScheme.Ring κ) f
  letI := AffineExtensionCoordinates.tower (AdditiveGroupScheme.Ring κ) f
  letI : Module.FaithfullyFlat (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm) :=
    AffineExtensionCoordinates.faithfullyFlat _ f
      (L.identityCentralPrimitiveMap_gamma_faithfullyFlat D m hm r hr)
  letI : IsMonHom (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).inv :=
    (L.identityCentralElementaryGamma_group_iso D m hm).2
  letI : IsMonHom (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ)
      (L.identityCentralElementaryGamma D m hm)) := by
    rw [AffineExtensionCoordinates.projection_eq]
    exact CategoryTheory.instIsMonHomComp _ _
  have hk : IsPullback (GroupSchemeKernel.inclusion f) (CartesianMonoidalCategory.toUnit _)
      ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
        AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ)
          (L.identityCentralElementaryGamma D m hm)) η[AdditiveGroupScheme.object κ] := by
    rw [AffineExtensionCoordinates.projection_triangle]
    exact L.identityCentralPrimitiveWholeKernel_square D m hm r
  exact L.identityCentralGaTopKernelCharacter_extend D m hm (GroupSchemeKernel.inclusion f) hk φ

/-- In the positive branch first primitive supplies Ga quotient
and whole kernel. All its group characters extend. No primitive/quotient certificate. -/
theorem identityCentral_exists_primitive_quotient_extension
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    ∃ r : L.identityCentralPrimitives D m hm, r ≠ 0 ∧
      (NaiveOrthogonal.globalPullback (L.identityCentralPrimitiveMap D m hm r.1)).toRingHom.FaithfullyFlat ∧
      (letI : GrpObj (L.identityCentralPrimitiveWholeKernel D m hm r) :=
        GroupSchemeKernel.groupObject (L.identityCentralPrimitiveMap D m hm r.1)
       ∀ (φ : L.identityCentralPrimitiveWholeKernel D m hm r ⟶ AdditiveGroupScheme.object κ)
         [IsMonHom φ], ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
           IsMonHom χ ∧ GroupSchemeKernel.inclusion (L.identityCentralPrimitiveMap D m hm r.1) ≫ χ = φ) := by
  obtain ⟨r,hr⟩ := L.identityCentralPrimitives_exists_nonzero D m hm hU
  exact ⟨r,hr,L.identityCentralPrimitiveMap_gamma_faithfullyFlat D m hm r hr,
    fun φ _ => L.identityCentralPrimitiveWholeKernel_extend D m hm r hr φ⟩
end LocalDensityMass.BasedLattice
