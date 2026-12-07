import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityCore
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenSubgroupUnitDimension

/-! The dimensions of the reduced kernel and its identity component.
The groups, inclusion and unit laws are retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance identityDimensionCore1 : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance identityDimensionCore2 : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance identityDimensionCore3 : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance identityDimensionCore4 : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm
local instance identityDimensionCore5 : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance identityDimensionCore6 : IsAffine (L.reducedKernelIdentityObject D m hm).left := by
  change IsAffine (Spec _)
  infer_instance
local instance identityDimensionCore7 : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Same U⁰ and U, through their open group inclusion and units.
The open inclusion identifies the unit stalks. -/
theorem reducedKernelIdentity_dimension :
    topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      topologicalKrullDim (L.residualReducedKernelObject D m hm).left :=
  GroupGammaUnitFibre.openSubgroup_dimension (L.reducedKernelIdentityInclusion D m hm)

end LocalDensityMass.BasedLattice
