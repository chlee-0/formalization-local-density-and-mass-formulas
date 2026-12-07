import LocalDensityMass.Foundations.Representations.WholeCharacterIntersection
import LocalDensityMass.Foundations.Representations.ProjectiveRegularScalarAction

/-! Finite whole character-kernel intersections,including the empty
family. Multiplicative GL1 characters use the EXISTING closed-stage record and
unit pullbacks, including the empty family. No reduction occurs. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj commutatorElement
namespace LocalDensityMass.MultiplicativeCharacterIntersection
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGL1 : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]

/-- Reuse the EXISTING closed-stage record. No replacement subgroup class. -/
abbrev Stage := WholeCharacterIntersection.Stage G

abbrev Character := {χ : G ⟶ Unitriangular.glObject k 1 // IsMonHom χ}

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
  | [] => WholeCharacterIntersection.top G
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
      IsPullback (projection N χ) (toUnit _) (N.inclusion ≫ χ.1) η[Unitriangular.glObject k 1] := by
  letI := (cut N χ).group
  dsimp only [cut]
  refine ⟨GroupSchemeKernel.inclusion_isMonHom _,GroupSchemeKernel.inclusion_closed _,?_⟩
  change IsPullback (pullback.fst (N.inclusion ≫ χ.1) η[Unitriangular.glObject k 1])
    (toUnit _) (N.inclusion ≫ χ.1) η[Unitriangular.glObject k 1]
  have h := IsPullback.of_hasPullback (N.inclusion ≫ χ.1) η[Unitriangular.glObject k 1]
  simpa only [show pullback.snd (N.inclusion ≫ χ.1) η[Unitriangular.glObject k 1] = toUnit _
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


omit N χ in
/-- Joint identity equations define the point subgroup. -/
def pointSubgroup (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) : Subgroup (X ⟶ G) where
  carrier := {p | ∀ ψ ∈ cs, p ≫ ψ.val = 1}
  one_mem' := by
    intro ψ hψ
    letI : IsMonHom ψ.val := ψ.property
    exact MonObj.one_comp _
  mul_mem' hp hq := by
    intro ψ hψ
    letI : IsMonHom ψ.val := ψ.property
    rw [MonObj.mul_comp,hp ψ hψ,hq ψ hψ,one_mul]
  inv_mem' hp := by
    intro ψ hψ
    letI : IsMonHom ψ.val := ψ.property
    exact (map_inv (GroupSchemeKernel.pointHom ψ.val X) _).trans
      ((congrArg Inv.inv (hp ψ hψ)).trans inv_one)

omit N χ in
/-- The entire intersection is normal on every scheme test. -/
theorem pointSubgroup_normal (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) : (pointSubgroup cs X).Normal := by
  constructor
  intro p hp g ψ hψ
  letI : IsMonHom ψ.val := ψ.property
  have he := map_mul (GroupSchemeKernel.pointHom ψ.val X) (g*p) g⁻¹
  change (g*p*g⁻¹) ≫ ψ.val = _ at he
  rw [map_mul,map_inv] at he
  change (g*p*g⁻¹) ≫ ψ.val = (g ≫ ψ.val)*(p ≫ ψ.val)*(g ≫ ψ.val)⁻¹ at he
  rw [hp ψ hψ,mul_one,mul_inv_cancel] at he
  exact he

omit N χ in
/-- Exact whole inclusion range, rather than geometric-point membership. -/
theorem inclusion_range (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := (stage cs).group
    letI := (stage cs).isMonHom
    (GroupSchemeKernel.pointHom (stage cs).inclusion X).range = pointSubgroup cs X := by
  letI := (stage cs).group
  letI := (stage cs).isMonHom
  ext p
  change (∃ q : X ⟶ (stage cs).object, q ≫ (stage cs).inclusion = p) ↔
    ∀ ψ ∈ cs, p ≫ ψ.val = 1
  exact factors_iff cs X p

omit N χ in
/-- Normality of the closed inclusion, on every receiver. -/
theorem inclusion_normal (cs : List (Character G))
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := (stage cs).group
    letI := (stage cs).isMonHom
    (GroupSchemeKernel.pointHom (stage cs).inclusion X).range.Normal := by
  letI := (stage cs).group
  letI := (stage cs).isMonHom
  rw [inclusion_range]
  exact pointSubgroup_normal cs X

omit N χ in
/-- The old unique whole witness supplies a regular lift. -/
def lift (cs : List (Character G))
    {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : ∀ ψ ∈ cs, p ≫ ψ.val = 1) : X ⟶ (stage cs).object :=
  Classical.choose ((unique_lift cs X p).mpr hp)

omit N χ in
theorem lift_inclusion (cs : List (Character G))
    {X : Over (NaiveOrthogonal.Base (A := k))} (p : X ⟶ G)
    (hp : ∀ ψ ∈ cs, p ≫ ψ.val = 1) : lift cs p hp ≫ (stage cs).inclusion = p :=
  (Classical.choose_spec ((unique_lift cs X p).mpr hp)).1

omit N in
/-- Genuine regular GL1 characters kill every whole commutator. -/
theorem commutator_identity (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G) :
    ⁅p,q⁆ ≫ χ.val = 1 := by
  apply (RepresentationProjectiveCharts.scalarUnitEquiv X).injective
  change RepresentationProjectiveCharts.scalarUnitEquiv X
    (GroupSchemeKernel.pointHom χ.val X ⁅p,q⁆) = _
  rw [map_commutatorElement,map_commutatorElement,map_one,
    commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

omit N χ in
/-- Entire regular universal commutator lifts into the JOINT intersection. -/
def commutatorLift (cs : List (Character G)) : G ⊗ G ⟶ (stage cs).object :=
  lift cs ⁅fst G G,snd G G⁆ (fun ψ _ => commutator_identity ψ _ _ _)

omit N χ in
theorem commutatorLift_triangle (cs : List (Character G)) :
    commutatorLift cs ≫ (stage cs).inclusion = ⁅fst G G,snd G G⁆ :=
  lift_inclusion cs _ _

end LocalDensityMass.MultiplicativeCharacterIntersection
