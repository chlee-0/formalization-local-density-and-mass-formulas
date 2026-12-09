import LocalDensityMass.Geometry.Components.ComponentSchemes.ReductionComponents
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup

/-! Component comparison of the full phi kernel and its reduction U. All maps are the inclusions and true field pullbacks.
No exactness/identity-component/reductive-quotient certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelComponentsSourceGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance kernelComponentsFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance kernelComponentsReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance kernelComponentsFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1

/-- Same reduced/full kernel inclusion is a homeomorphism. -/
def residualReducedKernelHomeo :
    (L.residualReducedKernelObject D m hm).left ≃ₜ (L.residualKernelObject D m hm).left :=
  AffineGroupReduction.inclusionHomeo (L.residualKernelObject D m hm)

/-- Residue field topological components of U and ker phi genuinely agree. -/
def residualReducedKernelComponentsEquiv :
    ConnectedComponents (L.residualReducedKernelObject D m hm).left ≃
      ConnectedComponents (L.residualKernelObject D m hm).left :=
  AffineGroupReduction.components (L.residualKernelObject D m hm)

theorem residualReducedKernelComponentsEquiv_mk
    (x : (L.residualReducedKernelObject D m hm).left) :
    L.residualReducedKernelComponentsEquiv D m hm (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((L.residualReducedKernelInclusion D m hm).left x) := rfl

/-- Reduction/full-kernel topology agrees on every scheme
base change, retaining the true pulled-back inclusion and both projections. -/
def residualReducedKernelBaseChangeHomeo {T : Scheme.{u}}
    (d : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    ((Over.pullback d).obj (L.residualReducedKernelObject D m hm)).left ≃ₜ
      ((Over.pullback d).obj (L.residualKernelObject D m hm)).left :=
  AffineGroupReduction.baseChangeHomeo (L.residualKernelObject D m hm) d

/-- Every base-changed topological component comparison is literal inclusion. -/
def residualReducedKernelBaseChangeComponentsEquiv {T : Scheme.{u}}
    (d : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    ConnectedComponents ((Over.pullback d).obj (L.residualReducedKernelObject D m hm)).left ≃
      ConnectedComponents ((Over.pullback d).obj (L.residualKernelObject D m hm)).left :=
  AffineGroupReduction.baseChangeComponents (L.residualKernelObject D m hm) d


variable (K : Type u) [Field K] [Algebra κ K]
local instance kernelComponentsFullHom : IsMonHom (L.residualKernelInclusion D m hm) :=
  L.residualKernelInclusion_isMonHom D m hm
local instance kernelComponentsReducedHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) :=
  L.residualReducedKernelSourceInclusion_isMonHom D m hm

/-- True-field-fibre component group equivalence, not a transferred
structure on the old Pi. Every receiving field is allowed. -/
def residualReducedKernelFieldComponentsMulEquiv :
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualReducedKernelObject D m hm)) ≃*
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualKernelObject D m hm)) :=
  AffineGroupReduction.fieldComponentsMulEquiv (L.residualKernelObject D m hm) K

theorem residualReducedKernelFieldComponentsMulEquiv_projection
    (p : ComponentPointGroup.Points ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualReducedKernelObject D m hm))) :
    L.residualReducedKernelFieldComponentsMulEquiv D m hm K (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (p ≫
        (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
          (L.residualReducedKernelInclusion D m hm)) := rfl

/-- The whole group equivalence agrees with the topological component
comparison. Over algebraically closed fields the classes cover every component. -/
theorem residualKernelFieldComponents_classes
    (c : ComponentPointGroup.Group
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.residualReducedKernelObject D m hm))) :
    ComponentPointGroup.classes _ (L.residualReducedKernelFieldComponentsMulEquiv D m hm K c) =
      L.residualReducedKernelBaseChangeComponentsEquiv D m hm
        (GroupFiberNeighborhood.scalarBaseMap (A := κ) K) (ComponentPointGroup.classes _ c) := by
  refine Quotient.inductionOn c ?_
  intro p
  rfl

/-- Full-kernel component map into same field fibre. -/
def residualKernelFieldComponentHom :
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualKernelObject D m hm)) →*
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.componentResidueObject D m)) :=
  ComponentPointGroup.map ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
    (L.residualKernelInclusion D m hm))

/-- U component map into same field fibre. -/
def residualReducedKernelFieldComponentHom :
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualReducedKernelObject D m hm)) →*
    ComponentPointGroup.Group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.componentResidueObject D m)) :=
  ComponentPointGroup.map ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
    (L.residualReducedKernelSourceInclusion D m hm))

/-- The entire component-group triangle commutes with inclusion,
not just selected reflection values or geometric representatives. -/
theorem residualKernelFieldComponents_triangle :
    L.residualReducedKernelFieldComponentHom D m hm K =
      (L.residualKernelFieldComponentHom D m hm K).comp
        (L.residualReducedKernelFieldComponentsMulEquiv D m hm K).toMonoidHom := by
  apply MonoidHom.ext
  intro c
  refine Quotient.inductionOn c ?_
  intro p
  change ComponentPointGroup.projection _ (p ≫ (Over.pullback _).map
      (L.residualReducedKernelInclusion D m hm ≫ L.residualKernelInclusion D m hm)) =
    ComponentPointGroup.projection _ ((p ≫ (Over.pullback _).map
      (L.residualReducedKernelInclusion D m hm)) ≫ (Over.pullback _).map
        (L.residualKernelInclusion D m hm))
  rw [Functor.map_comp,Category.assoc]

/-- Same reduced and full kernel have exactly the same component image
in the source, without assuming component exactness or injectivity. -/
theorem residualKernelFieldComponent_range :
    (L.residualReducedKernelFieldComponentHom D m hm K).range =
      (L.residualKernelFieldComponentHom D m hm K).range := by
  rw [L.residualKernelFieldComponents_triangle]
  ext c
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := (L.residualReducedKernelFieldComponentsMulEquiv D m hm K).surjective v
    exact ⟨u,congrArg (L.residualKernelFieldComponentHom D m hm K) hu⟩

end LocalDensityMass.BasedLattice
