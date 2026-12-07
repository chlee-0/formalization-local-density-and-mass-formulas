import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelTopology
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic

/-! Reduced kernel group, inclusions, and reduced-test point kernel.
No smoothness premise for the whole kernel or for the receiving scheme. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance reducedKernelGroupCoreSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance reducedKernelGroupCoreTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance reducedKernelGroupCoreMapHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm

local instance reducedKernelGroupCoreOwnGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm


local instance reducedKernelGroupCoreAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance reducedKernelGroupCoreFiniteType : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2


def residualReducedKernelGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  AffineGroupReduction.groupObject (L.residualKernelObject D m hm)
local instance reducedKernelGroupCoreReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm



/-- Reduction/whole kernel inclusion preserve all group laws. -/
theorem residualReducedKernelInclusion_isMonHom :
    IsMonHom (L.residualReducedKernelInclusion D m hm) :=
  AffineGroupReduction.inclusion_isMonHom (L.residualKernelObject D m hm)

theorem residualReducedKernelSourceInclusion_isMonHom :
    IsMonHom (L.residualReducedKernelSourceInclusion D m hm) := by
  letI := L.residualReducedKernelInclusion_isMonHom D m hm
  letI := L.residualKernelInclusion_isMonHom D m hm
  exact CategoryTheory.instIsMonHomComp _ _

/-- The whole U inclusion has unit composite with phi,
without any restrictions on receiving scheme points. -/
theorem residualReducedKernelSourceInclusion_identity :
    L.residualReducedKernelSourceInclusion D m hm ≫ L.residualProductMap D m hm = 1 := by
  change (L.residualReducedKernelInclusion D m hm ≫ L.residualKernelInclusion D m hm) ≫ _ = _
  rw [Category.assoc,L.residualKernelInclusion_identity,MonObj.comp_one]



/-- Reduced kernel is an affine reduced finite-type group. -/
theorem residualReducedKernel_geometry :
    IsAffine (L.residualReducedKernelObject D m hm).left ∧
      LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom ∧
      IsReduced (L.residualReducedKernelObject D m hm).left :=
  AffineGroupReduction.geometry (L.residualKernelObject D m hm)

/-- Every further field fibre of same U is actually reduced. -/
theorem residualReducedKernelField_reduced (K : Type u) [Field K] [Algebra κ K] :
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualReducedKernelObject D m hm)).left :=
  AffineGroupReduction.field_reduced (L.residualKernelObject D m hm) K

/-- All reduced global-section schemes have the exact kernel group;
all field tests are included, with no closedness/degree/finite-size premise. -/
def residualReducedKernelPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ)))
    [_root_.IsReduced (NaiveOrthogonal.globalRing X)] :
    (X ⟶ L.residualReducedKernelObject D m hm) ≃* (L.residualProductPointHom D m hm X).ker := by
  letI : GrpObj (AffineGroupReduction.object (L.residualKernelObject D m hm)) :=
    AffineGroupReduction.groupObject (L.residualKernelObject D m hm)
  exact (AffineGroupReduction.pointsMulEquiv (L.residualKernelObject D m hm) X).trans
    (L.residualKernelPointsMulEquiv D m hm X)

@[simp] theorem residualReducedKernelPointsMulEquiv_apply
    (X : Over (NaiveOrthogonal.Base (A := κ))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    (L.residualReducedKernelPointsMulEquiv D m hm X p).val =
      p ≫ L.residualReducedKernelSourceInclusion D m hm := by
  change (p ≫ L.residualReducedKernelInclusion D m hm) ≫
    L.residualKernelInclusion D m hm = _
  exact Category.assoc _ _ _
end LocalDensityMass.BasedLattice
