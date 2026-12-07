import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReductionTopology

/-! The kernel reduction and its closed inclusions.
The group and smoothness tails stay in SourceResidualKernel. -/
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
local instance reducedKernelTopologySourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance reducedKernelTopologyTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance reducedKernelTopologyMapHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm

local instance reducedKernelTopologyOwnGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm


local instance reducedKernelTopologyAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance reducedKernelTopologyFiniteType : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2

/-- U is literally Spec of the whole kernel Gamma nilradical quotient. -/
def residualReducedKernelObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  AffineGroupReduction.object (L.residualKernelObject D m hm)

def residualReducedKernelInclusion :
    L.residualReducedKernelObject D m hm ⟶ L.residualKernelObject D m hm :=
  AffineGroupReduction.inclusion (L.residualKernelObject D m hm)

def residualReducedKernelSourceInclusion :
    L.residualReducedKernelObject D m hm ⟶ L.componentResidueObject D m :=
  L.residualReducedKernelInclusion D m hm ≫ L.residualKernelInclusion D m hm

/-- The U inclusion is closed in both kernel and source. -/
theorem residualReducedKernelInclusion_closed :
    IsClosedImmersion (L.residualReducedKernelInclusion D m hm).left :=
  AffineGroupReduction.inclusion_closed (L.residualKernelObject D m hm)

theorem residualReducedKernelSourceInclusion_closed :
    IsClosedImmersion (L.residualReducedKernelSourceInclusion D m hm).left := by
  letI := L.residualReducedKernelInclusion_closed D m hm
  letI := L.residualKernelInclusion_closed D m hm
  change IsClosedImmersion (_ ≫ _)
  infer_instance

end LocalDensityMass.BasedLattice
