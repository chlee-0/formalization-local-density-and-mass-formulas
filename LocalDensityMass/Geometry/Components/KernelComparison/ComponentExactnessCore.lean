import LocalDensityMass.Geometry.Components.KernelComparison.ResidualComponentSequenceCore
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedSubgroupCoordinates
import LocalDensityMass.Geometry.Residual.ResidualIdentityFactor
import LocalDensityMass.Geometry.Residual.SymplecticNormalFixedSpace

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Topology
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
local instance middleExactnessGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance middleExactnessSourceRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance middleExactnessSourceAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance middleExactnessSourceAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance middleExactnessPiGAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) := L.componentTargetGroup D m
local instance middleExactnessPiGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance middleExactnessHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance middleExactnessPiHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance middleExactnessUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance middleExactnessPiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance middleExactnessG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance middleExactnessH0Group : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance middleExactnessFullGroup : GrpObj (L.residualKernelObject D m hm) := L.residualKernelGroup D m hm
local instance middleExactnessMiddleGroup : GrpObj (L.componentSequenceKernel D m hm) := L.componentSequenceKernelGroup D m hm
local instance middleExactnessRightHom : IsMonHom (L.ambientComponentsToResidual D m hm) := L.ambientComponentsToResidual_isMonHom D m hm
local instance middleExactnessPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance middleExactnessPiGHom : IsMonHom (L.residueComponentGroupMap D m) := L.residueComponentGroupMap_isMonHom D m
local instance middleExactnessPiHHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance middleExactnessPiUHom : IsMonHom (L.reducedKernelComponentProjection D m hm) := L.reducedKernelComponentProjection_isMonHom D m hm
local instance middleExactnessGAffine : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
local instance middleExactnessGFT : LocallyOfFiniteType (L.componentResidueObject D m).hom := (L.componentResidue_geometry D m).2
local instance middleExactnessPiGFinite : IsFinite (L.componentTargetObject D m).hom := L.invariantComponentProjection_finite D m
local instance middleExactnessPiGFT : LocallyOfFiniteType (L.componentTargetObject D m).hom := inferInstance
local instance middleExactnessPiGAffine : IsAffine (L.componentTargetObject D m).left := ComponentAffine.finiteScheme_isAffine _
local instance middleExactnessPiUFinite : IsFinite (L.reducedKernelComponentInvariantScheme D m hm).hom := (L.reducedKernelComponentInvariantScheme_geometry D m hm).1
local instance middleExactnessPiUAffine : IsAffine (L.reducedKernelComponentInvariantScheme D m hm).left := ComponentAffine.finiteScheme_isAffine _
local instance middleExactnessG0Affine : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.identityKernelRing D m))))
local instance middleExactnessHAffine : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance middleExactnessHFT : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
local instance middleExactnessH0Affine : IsAffine (L.residualIdentityObject D).left := (L.residualIdentity_geometry D).1
local instance middleExactnessH0FT : LocallyOfFiniteType (L.residualIdentityObject D).hom := (L.residualIdentity_geometry D).2
local instance middleExactnessFullAffine : IsAffine (L.residualKernelObject D m hm).left := (L.residualKernel_geometry D m hm).1
local instance middleExactnessFullFT : LocallyOfFiniteType (L.residualKernelObject D m hm).hom := (L.residualKernel_geometry D m hm).2
local instance middleExactnessMiddleClosed : IsClosedImmersion (GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm)).left := GroupSchemeKernel.inclusion_closed _
local instance middleExactnessMiddleMono : Mono (GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm)) := GroupSchemeKernel.inclusion_mono _
local instance middleExactnessMiddleFinite : IsFinite (L.componentSequenceKernel D m hm).hom := by
  have h : (GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm)).left ≫
      (L.componentTargetObject D m).hom = (L.componentSequenceKernel D m hm).hom := Over.w _
  rw [← h]
  infer_instance
local instance middleExactnessMiddleAffine : IsAffine (L.componentSequenceKernel D m hm).left := ComponentAffine.finiteScheme_isAffine _
local instance middleExactnessMiddleFT : LocallyOfFiniteType (L.componentSequenceKernel D m hm).hom := inferInstance

/-- Finite smooth ambient component ring is semisimple. Its closed kernel coordinate quotient is therefore semisimple, with no reducedness
certificate for the kernel. This does not apply to the distinct q-kernel. -/
theorem componentSequenceKernel_global_semisimple :
    IsSemisimpleRing (NaiveOrthogonal.globalRing (L.componentSequenceKernel D m hm)) := by
  letI : Smooth (L.componentTargetObject D m).hom := L.invariantComponentProjection_smooth D m
  letI : IsReduced (L.componentTargetObject D m).left := AffineReducedField.smooth_reduced _
  letI : Module.Finite κ (NaiveOrthogonal.globalRing (L.componentTargetObject D m)) :=
    ComponentAffine.finiteScheme_globalFinite _
  letI : IsArtinianRing (NaiveOrthogonal.globalRing (L.componentTargetObject D m)) := IsArtinianRing.of_finite κ _
  letI : IsSemisimpleRing (NaiveOrthogonal.globalRing (L.componentTargetObject D m)) :=
    IsArtinianRing.isSemisimpleRing_of_isReduced _
  exact RingHom.isSemisimpleRing_of_surjective
    (NaiveOrthogonal.globalPullback (GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm))).toRingHom
    (AffineClosedSubgroupCoordinates.surjective _)

theorem componentSequenceKernel_reduced : IsReduced (L.componentSequenceKernel D m hm).left := by
  letI := L.componentSequenceKernel_global_semisimple D m hm
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing (L.componentSequenceKernel D m hm)) := inferInstance
  letI : IsReduced (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.componentSequenceKernel D m hm))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of
      (NaiveOrthogonal.globalRing (L.componentSequenceKernel D m hm)))))
  exact isReduced_of_isOpenImmersion (ComponentAffine.globalIso (L.componentSequenceKernel D m hm)).hom.left

omit [IsAdicComplete (IsLocalRing.maximalIdeal A) A] in
/-- Same H component global algebra is actually semisimple, from finite
Smooth geometry over the perfect field. -/
theorem residualComponent_global_semisimple :
    IsSemisimpleRing (NaiveOrthogonal.globalRing (L.residualComponentObject D)) := by
  letI := (L.residualComponentObject_geometry D).1
  letI := (L.residualComponentObject_geometry D).2
  letI : IsAffine (L.residualComponentObject D).left := ComponentAffine.finiteScheme_isAffine _
  letI : IsReduced (L.residualComponentObject D).left := AffineReducedField.smooth_reduced _
  letI : Module.Finite κ (NaiveOrthogonal.globalRing (L.residualComponentObject D)) := ComponentAffine.finiteScheme_globalFinite _
  letI : IsArtinianRing (NaiveOrthogonal.globalRing (L.residualComponentObject D)) := IsArtinianRing.of_finite κ _
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

/-- Right component scheme-surjectivity is genuinely faithfully flat;
semisimple target coordinates give Flat without point-lift axioms. -/
theorem ambientComponentsToResidual_flat : Flat (L.ambientComponentsToResidual D m hm).left := by
  letI := (L.residualComponentObject_geometry D).1
  letI : IsAffine (L.residualComponentObject D).left := ComponentAffine.finiteScheme_isAffine _
  letI := L.residualComponent_global_semisimple D
  apply (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr
  change (NaiveOrthogonal.globalPullback (L.ambientComponentsToResidual D m hm)).toRingHom.Flat
  letI : Algebra (NaiveOrthogonal.globalRing (L.residualComponentObject D))
      (NaiveOrthogonal.globalRing (L.componentTargetObject D m)) :=
    (NaiveOrthogonal.globalPullback (L.ambientComponentsToResidual D m hm)).toAlgebra
  exact TensorFixedScalar.semisimple_flat

theorem ambientComponentsToResidual_finitePresentation :
    LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left := by
  letI := (L.residualComponentObject_geometry D).1
  letI : IsAffine (L.residualComponentObject D).left := ComponentAffine.finiteScheme_isAffine _
  exact AffineGroupFlatNeighborhood.map_finitePresentation _


end LocalDensityMass.BasedLattice
