import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMapCore
import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGroupQuotient
import LocalDensityMass.Geometry.Components.ComponentSchemes.ResidualComponentTarget

/-! Same H component group and the right component arrow.
The full triangle, scheme-surjectivity and zero composite with U component injection are proved. Middle exactness is not asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance sequenceHGroupTail : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance sequenceHAffineTail : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance sequenceHFTTail : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2

local instance sequencePiHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D

/-- Same H projection universally factors finite-etale group targets. -/
theorem residualComponentAffine_group_existsUnique {T : Type u}
    [CommRing T] [Algebra κ T] [Module.Finite κ T] [Algebra.Etale κ T]
    [GrpObj (AffineEtaleReduction.affine (A := κ) T)]
    (f : L.residualProductTarget D ⟶ AffineEtaleReduction.affine (A := κ) T) [IsMonHom f] :
    ∃! a : L.residualComponentObject D ⟶ AffineEtaleReduction.affine (A := κ) T,
      L.residualComponentProjection D ≫ a = f ∧ IsMonHom a :=
  ComponentGalois.affine_group_existsUnique_factor (K := AlgebraicClosure κ) _ f

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance sequenceGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance sequencePiGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance sequencePiHFinite : Module.Finite κ (L.residualComponentAlgebra D) := (L.residualComponentAlgebra_finiteEtale D).1
local instance sequencePiHEtale : Algebra.Etale κ (L.residualComponentAlgebra D) := (L.residualComponentAlgebra_finiteEtale D).2
local instance sequencePiHAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualComponentAlgebra D)) := L.residualComponentGroup D
local instance sequencePhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance sequenceHProjectionHom : IsMonHom (L.residualComponentProjection D) := L.residualComponentProjection_isMonHom D
local instance sequenceCompositeHom : IsMonHom (L.residualProductMap D m hm ≫ L.residualComponentProjection D) := inferInstance

/-- The residual phi constructs the right component group map. -/
def ambientComponentsToResidual : L.componentTargetObject D m ⟶ L.residualComponentObject D :=
  Classical.choose (L.residueFiniteEtale_groupHom_existsUnique D m (L.residualComponentAlgebra D)
    (L.residualProductMap D m hm ≫ L.residualComponentProjection D) (L.sequenceCompositeHom D m hm))

theorem ambientComponentsToResidual_triangle :
    L.residueComponentGroupMap D m ≫ L.ambientComponentsToResidual D m hm =
      L.residualProductMap D m hm ≫ L.residualComponentProjection D :=
  (Classical.choose_spec (L.residueFiniteEtale_groupHom_existsUnique D m (L.residualComponentAlgebra D)
    (L.residualProductMap D m hm ≫ L.residualComponentProjection D) (L.sequenceCompositeHom D m hm))).1.1

theorem ambientComponentsToResidual_isMonHom : IsMonHom (L.ambientComponentsToResidual D m hm) :=
  (Classical.choose_spec (L.residueFiniteEtale_groupHom_existsUnique D m (L.residualComponentAlgebra D)
    (L.residualProductMap D m hm ≫ L.residualComponentProjection D) (L.sequenceCompositeHom D m hm))).1.2

local instance sequenceUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance sequencePiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance sequenceUProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) := L.reducedKernelComponentProjection_isMonHom D m hm
local instance sequenceRightHom : IsMonHom (L.ambientComponentsToResidual D m hm) := L.ambientComponentsToResidual_isMonHom D m hm
local instance sequenceLeftHom : IsMonHom (L.reducedKernelComponentsToAmbient D m hm) := L.reducedKernelComponentsToAmbient_isMonHom D m hm

/-- The component arrows compose to unit as entire schemes.
This is the complex condition; middle kernel=image remains separate. -/
theorem componentSequence_complex :
    L.reducedKernelComponentsToAmbient D m hm ≫ L.ambientComponentsToResidual D m hm = 1 := by
  let p := L.reducedKernelComponentProjection D m hm
  letI : Flat p.left := L.reducedKernelComponentProjection_flat D m hm
  letI : Surjective p.left := L.reducedKernelComponentProjection_surjective D m hm
  letI : Epi p.left := Flat.epi_of_flat_of_surjective p.left
  letI : Epi p := Over.epi_of_epi_left p
  apply (cancel_epi p).mp
  change L.reducedKernelComponentProjection D m hm ≫ _ = _
  rw [← Category.assoc,L.reducedKernelComponentsToAmbient_triangle D m hm]
  change (L.residualReducedKernelSourceInclusion D m hm ≫ L.residueComponentGroupMap D m) ≫ _ = _
  rw [Category.assoc,L.ambientComponentsToResidual_triangle,← Category.assoc,
    L.residualReducedKernelSourceInclusion_identity,MonObj.one_comp,MonObj.comp_one]

/-- Every scheme test retains the right component homomorphism. -/
def ambientComponentPointsToResidual (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.componentTargetObject D m) →* (X ⟶ L.residualComponentObject D) :=
  GroupSchemeKernel.pointHom (L.ambientComponentsToResidual D m hm) X

theorem ambientComponentPointsToResidual_source
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.componentResidueObject D m) :
    L.ambientComponentPointsToResidual D m hm X (p ≫ L.residueComponentGroupMap D m) =
      (p ≫ L.residualProductMap D m hm) ≫ L.residualComponentProjection D := by
  change (p ≫ _) ≫ _ = _
  rw [Category.assoc,L.ambientComponentsToResidual_triangle,Category.assoc]

theorem ambientComponentPointsToResidual_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : Y ⟶ X)
    (p : X ⟶ L.componentTargetObject D m) :
    L.ambientComponentPointsToResidual D m hm Y (f ≫ p) =
      f ≫ L.ambientComponentPointsToResidual D m hm X p := by
  change (f ≫ p) ≫ _ = f ≫ (p ≫ _)
  exact Category.assoc _ _ _

theorem componentSequence_points_complex
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelComponentInvariantScheme D m hm) :
    L.ambientComponentPointsToResidual D m hm X
      (L.reducedKernelComponentPointsToAmbient D m hm X p) = 1 := by
  change (p ≫ _) ≫ _ = 1
  rw [Category.assoc,L.componentSequence_complex,MonObj.comp_one]

/-- Component-sequence kernel, distinct from the q-kernel. -/
abbrev componentSequenceKernel := GroupSchemeKernel.object (L.ambientComponentsToResidual D m hm)
def componentSequenceKernelGroup : GrpObj (L.componentSequenceKernel D m hm) :=
  GroupSchemeKernel.groupObject _
local instance sequenceKernelGroup : GrpObj (L.componentSequenceKernel D m hm) := L.componentSequenceKernelGroup D m hm

/-- Constructed comparison into the full unit-fibre scheme. Middle
exactness is precisely the still-open assertion that this map is an iso. -/
def componentKernelComparison : L.reducedKernelComponentInvariantScheme D m hm ⟶
    L.componentSequenceKernel D m hm :=
  GroupSchemeKernel.lift (L.ambientComponentsToResidual D m hm)
    (L.reducedKernelComponentsToAmbient D m hm) (L.componentSequence_complex D m hm)

theorem componentKernelComparison_triangle :
    L.componentKernelComparison D m hm ≫ GroupSchemeKernel.inclusion
      (L.ambientComponentsToResidual D m hm) = L.reducedKernelComponentsToAmbient D m hm :=
  GroupSchemeKernel.lift_inclusion _ _ _

theorem componentKernelComparison_isMonHom : IsMonHom (L.componentKernelComparison D m hm) :=
  GroupSchemeKernel.lift_isMonHom _ _ _


end LocalDensityMass.BasedLattice
