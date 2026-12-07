import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityCore
import LocalDensityMass.Geometry.Smoothening.FiniteFieldReducedGroupSmooth

/-! Own Smoothness of same reduced U and its identity component.
No Smooth phi/whole-kernel or receiving Smoothness premise is added. -/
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
local instance checkedSmoothSourceFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance checkedSmoothSourceReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance checkedSmoothSourceFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance checkedSmoothSourceFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance checkedSmoothSourceReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance checkedSmoothSourceReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Residue-base Smooth of reduced kernel, derived without receiving
smoothness/geometric reducedness/H1 certificates. Unipotence remains open. -/
theorem residualReducedKernelProjection_smooth :
    Smooth (L.residualReducedKernelObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).1
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := (L.residualReducedKernel_geometry D m hm).2.2
  exact FiniteFieldReducedGroupSmooth.smooth _

/-- Smoothness of U gives Smoothness of its same κ U⁰. -/
theorem reducedKernelIdentity_smooth : Smooth (L.reducedKernelIdentityObject D m hm).hom := by
  letI := L.residualReducedKernelProjection_smooth D m hm
  exact ComponentGalois.identity_smooth (K := AlgebraicClosure κ) _

end LocalDensityMass.BasedLattice
