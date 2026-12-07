import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroupCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConnectedOpenSubgroup
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentUniversal

/-! Open identity-component GROUPS of U/full kernel.
Their coordinate kernels and geometric fibres are constructed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance identitySourceFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance identitySourceReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance identitySourceFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance identitySourceFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance identitySourceReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance identitySourceReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance identitySourceFullTargetGroup : GrpObj (L.kernelComponentInvariantScheme D m hm) := L.kernelComponentTargetGroup D m hm
local instance identitySourceReducedTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm

local instance identitySourceReducedProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  L.reducedKernelComponentProjection_isMonHom D m hm





/-- Entire U unit-fibre ideal, without a component ideal certificate. -/
theorem reducedKernelIdentityIdeal :
    Ideal.map (L.reducedKernelComponentCoordinates D m hm).toRingHom
      (RingHom.ker (L.reducedKernelComponentCounit D m hm).toRingHom) =
    Ideal.span ({(1 - ComponentGalois.identityIdempotent (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm))} : Set (NaiveOrthogonal.globalRing
        (L.residualReducedKernelObject D m hm))) := ComponentGalois.identityIdeal _



/-- The exact U identity point-kernel is normal for every scheme test. -/
theorem reducedKernelIdentity_normal (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom (L.reducedKernelComponentProjection D m hm) X).ker.Normal := inferInstance

/-- Identity unit fibre of the same full categorical kernel, without reducing it. -/
def fullKernelIdentityObject := ComponentGalois.identityObject (K := AlgebraicClosure κ)
  (L.residualKernelObject D m hm)
def fullKernelIdentityInclusion : L.fullKernelIdentityObject D m hm ⟶
    L.residualKernelObject D m hm := ComponentGalois.identityInclusion _
def fullKernelIdentityGroup : GrpObj (L.fullKernelIdentityObject D m hm) :=
  ComponentGalois.identityGroup _

theorem fullKernelIdentityInclusion_open :
    IsOpenImmersion (L.fullKernelIdentityInclusion D m hm).left :=
  ComponentGalois.identityInclusion_open _

theorem fullKernelIdentity_geometricallyConnected : ConnectedSpace
    (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] ComponentGalois.identityRing (K := AlgebraicClosure κ)
      (L.residualKernelObject D m hm))) := ComponentGalois.identity_geometricallyConnected _



local instance identityAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance identityAmbientAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance identityAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance identityAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance identityAmbientIdentityAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance identityAmbientIdentityGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance identityAmbientIdentityHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance identityOwnGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance identityOwnConnected : ConnectedSpace (L.reducedKernelIdentityObject D m hm).left := L.reducedKernelIdentity_connected D m hm
local instance identityOwnInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) := L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance identityUHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) := L.residualReducedKernelSourceInclusion_isMonHom D m hm

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- The retained Gtilde identity subgroup is genuinely open from its old identity localization. It is not used as a replacement for U⁰. -/
theorem identityKernelInclusion_open : IsOpenImmersion (L.identityKernelInclusion D m).left := by
  letI := L.identityKernel_localization D m
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (L.componentResidueRing D m)
    (L.identityKernelRing D m))))
  exact IsOpenImmersion.of_isLocalization (L.identityResidueIdempotent D m)

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
theorem identityKernelInclusion_closed : IsClosedImmersion (L.identityKernelInclusion D m).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

local instance identityAmbientOpen : IsOpenImmersion (L.identityKernelInclusion D m).left := L.identityKernelInclusion_open D m
local instance identityAmbientClosed : IsClosedImmersion (L.identityKernelInclusion D m).left := L.identityKernelInclusion_closed D m

private abbrev identityConnectedInclusion : L.identityKernelObject D m ⟶
    L.componentResidueObject D m := L.identityKernelInclusion D m
private abbrev identityConnectedMap : L.reducedKernelIdentityObject D m hm ⟶
    L.componentResidueObject D m :=
  L.reducedKernelIdentityInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm
local instance identityConnectedInclusionHom : IsMonHom (L.identityConnectedInclusion D m) :=
  L.identityKernelInclusion_isMonHom D m
local instance identityConnectedInclusionOpen : IsOpenImmersion (L.identityConnectedInclusion D m).left :=
  L.identityKernelInclusion_open D m
local instance identityConnectedInclusionClosed : IsClosedImmersion (L.identityConnectedInclusion D m).left :=
  L.identityKernelInclusion_closed D m
local instance identityConnectedMapHom : IsMonHom (L.identityConnectedMap D m hm) := by
  let j₀ : L.reducedKernelIdentityObject D m hm ⟶ L.residualReducedKernelObject D m hm :=
    L.reducedKernelIdentityInclusion D m hm
  let j₁ : L.residualReducedKernelObject D m hm ⟶ L.componentResidueObject D m :=
    L.residualReducedKernelSourceInclusion D m hm
  letI : IsMonHom j₀ := L.reducedKernelIdentityInclusion_isMonHom D m hm
  letI : IsMonHom j₁ := L.residualReducedKernelSourceInclusion_isMonHom D m hm
  exact CategoryTheory.instIsMonHomComp j₀ j₁

/-- U⁰ maps into the retained Gtilde⁰ by connectedness,
clopen subgroup geometry and the true unit, not by a factor certificate. -/
def reducedKernelIdentityToIdentity : L.reducedKernelIdentityObject D m hm ⟶ L.identityKernelObject D m :=
  ConnectedOpenSubgroup.factor (L.identityConnectedInclusion D m) (L.identityConnectedMap D m hm)

/-- The entire triangle retains the same U and Gtilde inclusions. -/
theorem reducedKernelIdentityToIdentity_triangle :
    L.reducedKernelIdentityToIdentity D m hm ≫ L.identityKernelInclusion D m =
      L.reducedKernelIdentityInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm :=
  ConnectedOpenSubgroup.factor_triangle (L.identityConnectedInclusion D m) (L.identityConnectedMap D m hm)

/-- The restricted map U⁰ → Gtilde⁰ is an κ group map. -/
theorem reducedKernelIdentityToIdentity_isMonHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  ConnectedOpenSubgroup.factor_isMonHom (L.identityConnectedInclusion D m) (L.identityConnectedMap D m hm)

/-- The whole triangle uniquely determines the restriction. -/
theorem reducedKernelIdentityToIdentity_unique
    (g : L.reducedKernelIdentityObject D m hm ⟶ L.identityKernelObject D m)
    (hg : g ≫ L.identityKernelInclusion D m =
      L.reducedKernelIdentityInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm) :
    g = L.reducedKernelIdentityToIdentity D m hm := ConnectedOpenSubgroup.factor_unique (L.identityConnectedInclusion D m)
    (L.identityConnectedMap D m hm) g hg

end LocalDensityMass.BasedLattice
