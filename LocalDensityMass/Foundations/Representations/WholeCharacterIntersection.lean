import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme

/-! Finite whole character-kernel intersections,including the empty
family. Every stage owns its group and closed inclusion. No reduction occurs. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.WholeCharacterIntersection
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- Transparent record of a closed subgroup, not a missing proof premise. -/
structure Stage where
  object : Over (NaiveOrthogonal.Base (A := k))
  group : GrpObj object
  inclusion : object ⟶ G
  isMonHom : letI := group; IsMonHom inclusion
  closed : IsClosedImmersion inclusion.left

abbrev Character := {χ : G ⟶ AdditiveGroupScheme.object k // IsMonHom χ}

/-- Empty intersection is literally the source. -/
def top : Stage G where
  object := G
  group := inferInstance
  inclusion := 𝟙 G
  isMonHom := inferInstance
  closed := inferInstanceAs (IsClosedImmersion (𝟙 G.left))

variable {G}
/-- Intersect the preceding subgroup with one more whole kernel. -/
def cut (N : Stage G) (χ : Character G) : Stage G := by
  letI := N.group
  letI : IsMonHom N.inclusion := N.isMonHom
  letI : IsMonHom χ.1 := χ.2
  let f := N.inclusion ≫ χ.1
  letI : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
  letI : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
  letI : IsClosedImmersion (GroupSchemeKernel.inclusion f).left := GroupSchemeKernel.inclusion_closed f
  letI : IsClosedImmersion N.inclusion.left := N.closed
  exact ⟨GroupSchemeKernel.object f,GroupSchemeKernel.groupObject f,
    GroupSchemeKernel.inclusion f ≫ N.inclusion,inferInstance,
    inferInstanceAs (IsClosedImmersion ((GroupSchemeKernel.inclusion f).left ≫ N.inclusion.left))⟩

/-- Each additional character cuts the whole preceding stage. -/
def stage : List (Character G) → Stage G
  | [] => top G
  | χ :: cs => cut (stage cs) χ

variable (N : Stage G) (χ : Character G)
local instance stageGroup : GrpObj N.object := N.group
local instance stageInclusion : IsMonHom N.inclusion := N.isMonHom
local instance characterGroup : IsMonHom χ.1 := χ.2

/-- Step projection is the whole-kernel inclusion. -/
def projection : (cut N χ).object ⟶ N.object := GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1)

theorem projection_triangle : projection N χ ≫ N.inclusion = (cut N χ).inclusion := rfl

theorem step_geometry :
    letI := (cut N χ).group
    IsMonHom (projection N χ) ∧ IsClosedImmersion (projection N χ).left ∧
      IsPullback (projection N χ) (toUnit _) (N.inclusion ≫ χ.1) η[AdditiveGroupScheme.object k] := by
  letI := (cut N χ).group
  dsimp only [cut]
  refine ⟨GroupSchemeKernel.inclusion_isMonHom _,GroupSchemeKernel.inclusion_closed _,?_⟩
  change IsPullback (pullback.fst (N.inclusion ≫ χ.1) η[AdditiveGroupScheme.object k])
    (toUnit _) (N.inclusion ≫ χ.1) η[AdditiveGroupScheme.object k]
  have h := IsPullback.of_hasPullback (N.inclusion ≫ χ.1) η[AdditiveGroupScheme.object k]
  simpa only [show pullback.snd (N.inclusion ≫ χ.1) η[AdditiveGroupScheme.object k] = toUnit _
    from Subsingleton.elim _ _] using h

/-- A genuinely nontrivial restricted character makes a proper scheme cut;
no reducedness,smoothness or dimension drop is assumed. -/
theorem step_not_isIso (h : N.inclusion ≫ χ.1 ≠ 1) : ¬ IsIso (projection N χ) := by
  intro hi
  letI := hi
  apply h
  apply (cancel_epi (projection N χ)).mp
  change GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1) ≫ (N.inclusion ≫ χ.1) = _
  rw [GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  rfl

/-- Entire morphism factorization through a single whole intersection step. -/
theorem cut_factors_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃ u : X ⟶ (cut N χ).object, u ≫ (cut N χ).inclusion = p) ↔
      (∃ v : X ⟶ N.object, v ≫ N.inclusion = p) ∧ p ≫ χ.1 = 1 := by
  dsimp only [cut]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨⟨u ≫ GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1),
      (Category.assoc _ _ _).trans hu⟩,?_⟩
    rw [← hu]
    change (u ≫ (GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1) ≫ N.inclusion)) ≫ χ.1 = 1
    rw [Category.assoc,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  · rintro ⟨⟨v,hv⟩,hp⟩
    have hk : v ≫ (N.inclusion ≫ χ.1) = 1 := by rw [← Category.assoc,hv,hp]
    refine ⟨GroupSchemeKernel.lift (N.inclusion ≫ χ.1) v hk,?_⟩
    change GroupSchemeKernel.lift (N.inclusion ≫ χ.1) v hk ≫
      (GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1) ≫ N.inclusion) = p
    rw [← Category.assoc,GroupSchemeKernel.lift_inclusion,hv]

omit N χ in
/-- All finite-family equations on every scheme test,including the empty
family,are exactly the morphism factorization through this stage. -/
theorem factors_iff (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃ u : X ⟶ (stage cs).object, u ≫ (stage cs).inclusion = p) ↔
      ∀ χ ∈ cs, p ≫ χ.1 = 1 := by
  induction cs with
  | nil =>
    constructor
    · intro h χ hχ
      cases hχ
    · intro h
      exact ⟨p,Category.comp_id p⟩
  | cons χ cs ih =>
    change (∃ u : X ⟶ (cut (stage cs) χ).object, u ≫ (cut (stage cs) χ).inclusion = p) ↔ _
    rw [cut_factors_iff,ih]
    constructor
    · rintro ⟨hs,hχ⟩ ψ hψ
      rcases List.mem_cons.mp hψ with he | hm
      · subst ψ
        exact hχ
      · exact hs ψ hm
    · intro hall
      exact ⟨fun ψ hm => hall ψ (by simp only [List.mem_cons]; exact Or.inr hm),hall χ (by simp)⟩

omit N χ in
/-- UNIQUE lift of every scheme test through the finite whole
intersection;closed mono retains infinitesimals, not just geometric points. -/
theorem unique_lift (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    (∃! u : X ⟶ (stage cs).object, u ≫ (stage cs).inclusion = p) ↔
      ∀ χ ∈ cs, p ≫ χ.1 = 1 := by
  letI : IsClosedImmersion (stage cs).inclusion.left := (stage cs).closed
  letI : Mono (stage cs).inclusion := Over.mono_of_mono_left _
  constructor
  · rintro ⟨u,hu,_⟩
    exact (factors_iff cs X p).mp ⟨u,hu⟩
  · intro hp
    obtain ⟨u,hu⟩ := (factors_iff cs X p).mpr hp
    exact ⟨u,hu,fun v hv => (cancel_mono (stage cs).inclusion).mp (hv.trans hu.symm)⟩

omit N χ in
/-- Closed intersection supplies affine finite-type geometry from its
inclusion. No Reduced/Smooth/connected intersection is asserted. -/
theorem geometry [IsAffine G.left] [LocallyOfFiniteType G.hom] (cs : List (Character G)) :
    IsAffine (stage cs).object.left ∧ LocallyOfFiniteType (stage cs).object.hom := by
  letI := (stage cs).closed
  letI : IsAffine (stage cs).object.left := isAffine_of_isAffineHom (stage cs).inclusion.left
  have h : LocallyOfFiniteType ((stage cs).inclusion.left ≫ G.hom) := inferInstance
  exact ⟨inferInstance,(stage cs).inclusion.w ▸ h⟩
end LocalDensityMass.WholeCharacterIntersection
