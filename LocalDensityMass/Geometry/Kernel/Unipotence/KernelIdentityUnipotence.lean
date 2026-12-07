import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnitriangular
import LocalDensityMass.Foundations.Unipotence.FiniteFieldSchemeUnipotence
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityNormality

/-! Universal rational unipotence of same residue field U⁰.
Its inclusion in same U supplies geometric two-group orders. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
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
local instance identityPointOrdersUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance identityPointOrdersOwnGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance identityPointOrdersOwnInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance identityPointOrdersUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance identityPointOrdersUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance identityPointOrdersOwnClosed : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm
local instance identityPointOrdersOwnMono : Mono (L.reducedKernelIdentityInclusion D m hm) := Over.mono_of_mono_left _
local instance identityPointOrdersOwnAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance identityPointOrdersOwnFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  have he : (L.reducedKernelIdentityInclusion D m hm).left ≫
      (L.residualReducedKernelObject D m hm).hom = (L.reducedKernelIdentityObject D m hm).hom :=
    (L.reducedKernelIdentityInclusion D m hm).w
  rw [← he]
  infer_instance
local instance identityPointOrdersUreduced : IsReduced (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).2.2
local instance identityPointOrdersOwnOpen : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm

local instance identityPointOrdersOwnReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm


/-- The closed residue field unitriangular embedding gives TWO-GROUPS on every scheme test, not only on geometric field points. -/
theorem reducedKernelIdentityPoints_isTwoGroup
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    IsPGroup 2 (X ⟶ L.reducedKernelIdentityObject D m hm) :=
  SchemeLinear.points_isTwoGroup_of_unitriangular _ (L.reducedKernelIdentity_unitriangular D m hm) X





end LocalDensityMass.BasedLattice
