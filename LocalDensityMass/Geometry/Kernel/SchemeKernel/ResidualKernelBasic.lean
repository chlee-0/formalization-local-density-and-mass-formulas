import LocalDensityMass.Geometry.Residual.ResidualProduct
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGeometryBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic

/-! Kernel of same residual phi, rather than the old Pi kernel.
Its true unit fibre/whole projections/all scheme points/reduction are retained. -/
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
local instance wholeKernelSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance wholeKernelTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance wholeKernelMapHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm

/-- The categorical unit pullback of the phi. -/
def residualKernelObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  GroupSchemeKernel.object (L.residualProductMap D m hm)

def residualKernelInclusion : L.residualKernelObject D m hm ⟶ L.componentResidueObject D m :=
  GroupSchemeKernel.inclusion (L.residualProductMap D m hm)

def residualKernelGroup : GrpObj (L.residualKernelObject D m hm) :=
  GroupSchemeKernel.groupObject (L.residualProductMap D m hm)
local instance wholeKernelOwnGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm

theorem residualKernelInclusion_isMonHom : IsMonHom (L.residualKernelInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom (L.residualProductMap D m hm)

theorem residualKernelInclusion_closed : IsClosedImmersion (L.residualKernelInclusion D m hm).left :=
  GroupSchemeKernel.inclusion_closed (L.residualProductMap D m hm)

/-- The entire kernel inclusion has unit composite with same phi. -/
theorem residualKernelInclusion_identity :
    L.residualKernelInclusion D m hm ≫ L.residualProductMap D m hm = 1 :=
  GroupSchemeKernel.inclusion_identity (L.residualProductMap D m hm)

/-- Same full kernel is affine and finite type. No reducedness is asserted. -/
theorem residualKernel_geometry :
    IsAffine (L.residualKernelObject D m hm).left ∧
      LocallyOfFiniteType (L.residualKernelObject D m hm).hom := by
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left :=
    (L.componentResidue_geometry D m).1
  letI : LocallyOfFiniteType (L.componentResidueProjection D m) :=
    (L.componentResidue_geometry D m).2
  letI : LocallyOfFiniteType (Over.mk (L.componentResidueProjection D m)).hom :=
    (L.componentResidue_geometry D m).2
  exact GroupSchemeKernel.geometry (L.residualProductMap D m hm)

/-- All-scheme group equivalence with the entire phi point kernel. -/
def residualKernelPointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.residualKernelObject D m hm) ≃* (L.residualProductPointHom D m hm X).ker :=
  GroupSchemeKernel.pointsMulEquiv (L.residualProductMap D m hm) X

@[simp] theorem residualKernelPointsMulEquiv_apply (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualKernelObject D m hm) :
    (L.residualKernelPointsMulEquiv D m hm X p).val = p ≫ L.residualKernelInclusion D m hm := rfl

theorem residualKernelPoints_normal (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (L.residualProductPointHom D m hm X).ker.Normal :=
  GroupSchemeKernel.pointKernel_normal (L.residualProductMap D m hm) X

end LocalDensityMass.BasedLattice
