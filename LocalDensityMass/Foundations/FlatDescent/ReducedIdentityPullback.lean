import LocalDensityMass.Foundations.GroupSchemes.ReducedIdentityFactor

/-! The entire closed subgroup pullback to (G_red)^0 has the same
reduced identity component and whole dimension as the subgroup.
Both projections and both inverse maps are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ReducedIdentityPullback
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
local instance ambientComponentGroup : GrpObj (SolvableConnectedComponent.object G) :=
  SolvableConnectedComponent.groupObject G
local instance ambientComponentAffine : IsAffine (SolvableConnectedComponent.object G).left :=
  (SolvableConnectedComponent.geometry G).1
local instance ambientComponentFinite : LocallyOfFiniteType (SolvableConnectedComponent.object G).hom :=
  (SolvableConnectedComponent.geometry G).2.1
local instance ambientComponentInclusionGroup : IsMonHom (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_isMonHom G
local instance ambientComponentInclusionMono : Mono (SolvableConnectedComponent.inclusion G) :=
  SolvableConnectedComponent.inclusion_mono G

variable {C : Over (NaiveOrthogonal.Base (A := k))} [GrpObj C]
  [IsAffine C.left] [LocallyOfFiniteType C.hom]
  (j : C ⟶ G) [IsMonHom j] [IsClosedImmersion j.left]
local instance subgroupMono : Mono j := Over.mono_of_mono_left _

/-- Same whole closed subgroup pulled back along the same ambient inclusion. -/
abbrev object := ClosedGroupPreimage.object (SolvableConnectedComponent.inclusion G) j
def groupObject : GrpObj (object G j) :=
  ClosedGroupPreimage.groupObject (SolvableConnectedComponent.inclusion G) j
local instance ownGroup : GrpObj (object G j) := groupObject G j
abbrev first : object G j ⟶ SolvableConnectedComponent.object G := pullback.fst _ _
abbrev second : object G j ⟶ C := pullback.snd _ _
theorem first_group : IsMonHom (first G j) := ClosedGroupPreimage.fst_isMonHom _ _
theorem second_group : IsMonHom (second G j) := ClosedGroupPreimage.snd_isMonHom _ _
theorem first_closed : IsClosedImmersion (first G j).left := ClosedGroupPreimage.fst_closed _ _
/-- The second projection is the closed base change of H→G. -/
theorem second_closed : IsClosedImmersion (second G j).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback (SolvableConnectedComponent.inclusion G) j).map (Over.forget _))
    (SolvableConnectedComponent.inclusion_closed G)
local instance firstMono : Mono (first G j) := by
  letI := first_closed G j
  exact Over.mono_of_mono_left _
local instance firstGroup : IsMonHom (first G j) := first_group G j
local instance secondGroup : IsMonHom (second G j) := second_group G j
local instance firstClosed : IsClosedImmersion (first G j).left := first_closed G j
local instance ownAffine : IsAffine (object G j).left := isAffine_of_isAffineHom (first G j).left
local instance ownFinite : LocallyOfFiniteType (object G j).hom := by
  rw [← (first G j).w]
  infer_instance

theorem geometry : IsAffine (object G j).left ∧ LocallyOfFiniteType (object G j).hom :=
  ⟨inferInstance, inferInstance⟩

/-- Finite series restricts along the second closed group Mono. -/
theorem series (h : BorelSubgroup.HasSolvableSeries C) : BorelSubgroup.HasSolvableSeries (object G j) := by
  letI := second_closed G j
  letI : Mono (second G j) := Over.mono_of_mono_left _
  exact h.of_mono (second G j)

theorem triangle : first G j ≫ SolvableConnectedComponent.inclusion G = second G j ≫ j :=
  pullback.condition

local instance subgroupComponentGroup : GrpObj (SolvableConnectedComponent.object C) :=
  SolvableConnectedComponent.groupObject C
local instance subgroupComponentReduced : IsReduced (SolvableConnectedComponent.object C).left :=
  (SolvableConnectedComponent.geometry C).2.2.1
local instance subgroupComponentConnected : ConnectedSpace (SolvableConnectedComponent.object C).left :=
  SolvableConnectedComponent.connected C
local instance subgroupComponentInclusionGroup : IsMonHom (SolvableConnectedComponent.inclusion C) :=
  SolvableConnectedComponent.inclusion_isMonHom C
local instance subgroupComponentInclusionMono : Mono (SolvableConnectedComponent.inclusion C) :=
  SolvableConnectedComponent.inclusion_mono C

/-- The subgroup component factors through both projections of the whole pullback. -/
def componentLift : SolvableConnectedComponent.object C ⟶ object G j :=
  pullback.lift (ReducedIdentityFactor.factor G (SolvableConnectedComponent.inclusion C ≫ j))
    (SolvableConnectedComponent.inclusion C) (ReducedIdentityFactor.factor_triangle G _)

theorem componentLift_first : componentLift G j ≫ first G j =
    ReducedIdentityFactor.factor G (SolvableConnectedComponent.inclusion C ≫ j) :=
  pullback.lift_fst _ _ _
theorem componentLift_second : componentLift G j ≫ second G j =
    SolvableConnectedComponent.inclusion C := pullback.lift_snd _ _ _

local instance liftFirstGroup : IsMonHom
    (ReducedIdentityFactor.factor G (SolvableConnectedComponent.inclusion C ≫ j)) :=
  ReducedIdentityFactor.factor_group G _
theorem componentLift_group : IsMonHom (componentLift G j) :=
  GroupSchemeKernel.factor_isMonHom (first G j) _ _ (componentLift_first G j)
local instance liftGroup : IsMonHom (componentLift G j) := componentLift_group G j

local instance pullbackComponentGroup : GrpObj (SolvableConnectedComponent.object (object G j)) :=
  SolvableConnectedComponent.groupObject (object G j)
local instance pullbackComponentReduced : IsReduced (SolvableConnectedComponent.object (object G j)).left :=
  (SolvableConnectedComponent.geometry (object G j)).2.2.1
local instance pullbackComponentConnected : ConnectedSpace (SolvableConnectedComponent.object (object G j)).left :=
  SolvableConnectedComponent.connected (object G j)
local instance pullbackComponentInclusionGroup : IsMonHom (SolvableConnectedComponent.inclusion (object G j)) :=
  SolvableConnectedComponent.inclusion_isMonHom (object G j)
local instance pullbackComponentInclusionMono : Mono (SolvableConnectedComponent.inclusion (object G j)) :=
  SolvableConnectedComponent.inclusion_mono (object G j)

def forward : SolvableConnectedComponent.object C ⟶ SolvableConnectedComponent.object (object G j) :=
  ReducedIdentityFactor.factor (object G j) (componentLift G j)
def backward : SolvableConnectedComponent.object (object G j) ⟶ SolvableConnectedComponent.object C :=
  ReducedIdentityFactor.factor C (SolvableConnectedComponent.inclusion (object G j) ≫ second G j)

theorem forward_triangle : forward G j ≫ SolvableConnectedComponent.inclusion (object G j) =
    componentLift G j := ReducedIdentityFactor.factor_triangle _ _
theorem backward_triangle : backward G j ≫ SolvableConnectedComponent.inclusion C =
    SolvableConnectedComponent.inclusion (object G j) ≫ second G j :=
  ReducedIdentityFactor.factor_triangle _ _
theorem forward_group : IsMonHom (forward G j) := ReducedIdentityFactor.factor_group _ _
theorem backward_group : IsMonHom (backward G j) := ReducedIdentityFactor.factor_group _ _

/-- Both inverse maps, proved by the unchanged whole inclusion triangles. -/
def componentIso : SolvableConnectedComponent.object C ≅
    SolvableConnectedComponent.object (object G j) where
  hom := forward G j
  inv := backward G j
  hom_inv_id := by
    apply (cancel_mono (SolvableConnectedComponent.inclusion C)).mp
    rw [Category.assoc, backward_triangle, ← Category.assoc,
      forward_triangle, componentLift_second, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (SolvableConnectedComponent.inclusion (object G j))).mp
    rw [Category.assoc, forward_triangle, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, componentLift_first]
      apply (cancel_mono (SolvableConnectedComponent.inclusion G)).mp
      rw [Category.assoc, ReducedIdentityFactor.factor_triangle,
        ← Category.assoc, backward_triangle, Category.assoc, ← triangle,
        ← Category.assoc]
    · rw [Category.assoc, componentLift_second, backward_triangle]

theorem componentIso_group : IsMonHom (componentIso G j).hom ∧ IsMonHom (componentIso G j).inv :=
  ⟨forward_group G j, backward_group G j⟩

/-- Both component inclusions still project to the same whole subgroup. -/
theorem componentIso_projections :
    (componentIso G j).hom ≫ SolvableConnectedComponent.inclusion (object G j) ≫ second G j =
      SolvableConnectedComponent.inclusion C ∧
    (componentIso G j).inv ≫ SolvableConnectedComponent.inclusion C =
      SolvableConnectedComponent.inclusion (object G j) ≫ second G j := by
  constructor
  · change forward G j ≫ SolvableConnectedComponent.inclusion (object G j) ≫ second G j = _
    rw [← Category.assoc, forward_triangle, componentLift_second]
  · exact backward_triangle G j

/-- The entire pullback and entire subgroup have the same dimension.
Neither of those whole schemes is assumed reduced, connected or smooth. -/
theorem dimension : topologicalKrullDim (object G j).left = topologicalKrullDim C.left := by
  have he := (componentIso G j).hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq
    (componentIso G j).hom.left
  exact (SolvableConnectedComponent.dimension (object G j)).symm.trans
    (he.symm.trans (SolvableConnectedComponent.dimension C))

end LocalDensityMass.ReducedIdentityPullback
