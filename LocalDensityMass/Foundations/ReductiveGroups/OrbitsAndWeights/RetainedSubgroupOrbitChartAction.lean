import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleOrbitOpen
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Restriction of a left action to a stable open and the corresponding right action. -/

noncomputable section

universe u

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitChartAction

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

attribute [local instance] Over.cartesianMonoidalCategory

variable {B : Scheme.{u}} {S O : Over B}

local notation "chart(" U ")" => OpenFactor.object U
local notation "inc(" U ")" => OpenFactor.inclusion U

private theorem chartRange (a : S ⊗ O ⟶ O) (U : O.left.Opens)
    (hs : a.left ⁻¹ᵁ U = (snd S O).left ⁻¹ᵁ U) :
    Set.range ((S ◁ inc(U)) ≫ a).left ⊆ (U : Set O.left) := by
  rintro _ ⟨z, rfl⟩
  have he : (S ◁ inc(U)) ≫ snd S O = snd S (chart(U)) ≫ inc(U) :=
    whiskerLeft_snd _ _
  have hz : (S ◁ inc(U)).left z ∈ (snd S O).left ⁻¹ᵁ U := by
    change ((S ◁ inc(U)) ≫ snd S O).left z ∈ U
    rw [he]
    change U.ι ((snd S (chart(U))).left z) ∈ (U : Set O.left)
    rw [← Scheme.Opens.range_ι]
    exact ⟨(snd S (chart(U))).left z, rfl⟩
  rw [← hs] at hz
  exact hz

/-- Restrict the action to the open by its range in the open immersion. -/
def restrictedLeftAction (a : S ⊗ O ⟶ O) (U : O.left.Opens)
    (hs : a.left ⁻¹ᵁ U = (snd S O).left ⁻¹ᵁ U) : S ⊗ chart(U) ⟶ chart(U) :=
  OpenFactor.lift _ U (chartRange a U hs)

theorem restrictedLeftAction_inclusion (a : S ⊗ O ⟶ O) (U : O.left.Opens)
    (hs : a.left ⁻¹ᵁ U = (snd S O).left ⁻¹ᵁ U) :
    restrictedLeftAction a U hs ≫ inc(U) = (S ◁ inc(U)) ≫ a :=
  OpenFactor.lift_inclusion _ _ _

variable (a : S ⊗ O ⟶ O) (U : O.left.Opens)
  (hs : a.left ⁻¹ᵁ U = (snd S O).left ⁻¹ᵁ U)

private theorem left_inclusion {W : Over B} (s : W ⟶ S) (x : W ⟶ chart(U)) :
    lift s x ≫ restrictedLeftAction a U hs ≫ inc(U) =
      lift s (x ≫ inc(U)) ≫ a := by
  rw [restrictedLeftAction_inclusion, ← Category.assoc, lift_whiskerLeft]

variable [GrpObj S]

/-- The right chart action evaluates the restricted left action on the inverse. -/
def restrictedRightAction : chart(U) ⊗ S ⟶ chart(U) :=
  lift ((snd (chart(U)) S)⁻¹) (fst (chart(U)) S) ≫ restrictedLeftAction a U hs

theorem restrictedRightAction_apply {W : Over B} (x : W ⟶ chart(U)) (s : W ⟶ S) :
    lift x s ≫ restrictedRightAction a U hs =
      lift s⁻¹ x ≫ restrictedLeftAction a U hs := by
  rw [restrictedRightAction, ← Category.assoc, comp_lift, GrpObj.comp_inv, lift_snd, lift_fst]

private theorem inclusion_mono : Mono (inc(U)) :=
  have : Mono (inc(U)).left := by
    change Mono U.ι
    infer_instance
  Over.mono_of_mono_left _

/-- The right chart action has the group unit on every scheme test. -/
theorem restrictedRightAction_one
    (hunit : (η[S] ▷ O) ≫ a = (λ_ O).hom)
    {W : Over B} (x : W ⟶ chart(U)) :
    lift x (1 : W ⟶ S) ≫ restrictedRightAction a U hs = x := by
  let := inclusion_mono U
  apply (cancel_mono (inc(U))).mp
  rw [restrictedRightAction_apply, inv_one, Category.assoc, left_inclusion]
  have h : (λ_ O).inv ≫ (η[S] ▷ O) = lift (1 : O ⟶ S) (𝟙 O) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.one_def]
  have he : lift (1 : O ⟶ S) (𝟙 O) ≫ a = 𝟙 O := by
    rw [← h, Category.assoc, hunit, Iso.inv_hom_id]
  simpa only [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]
    using congrArg (fun f => (x ≫ inc(U)) ≫ f) he

/-- The right chart action uses the group multiplication on every scheme test. -/
theorem restrictedRightAction_mul
    (hmul : (μ[S] ▷ O) ≫ a = (α_ S S O).hom ≫ (S ◁ a) ≫ a)
    {W : Over B} (x : W ⟶ chart(U)) (s t : W ⟶ S) :
    lift x (s * t) ≫ restrictedRightAction a U hs =
      lift (lift x s ≫ restrictedRightAction a U hs) t ≫ restrictedRightAction a U hs := by
  let := inclusion_mono U
  apply (cancel_mono (inc(U))).mp
  rw [restrictedRightAction_apply, restrictedRightAction_apply _ _ _ _ t,
    restrictedRightAction_apply, mul_inv_rev, Category.assoc, left_inclusion,
    Category.assoc, left_inclusion, Category.assoc, left_inclusion]
  let y := x ≫ inc(U)
  have hl : lift (lift t⁻¹ s⁻¹) y ≫ (μ[S] ▷ O) = lift (t⁻¹ * s⁻¹) y := by
    rw [lift_whiskerRight]
    rfl
  have hr : lift (lift t⁻¹ s⁻¹) y ≫ (α_ S S O).hom ≫ (S ◁ a) =
      lift t⁻¹ (lift s⁻¹ y ≫ a) := by
    rw [← Category.assoc, lift_lift_associator_hom, lift_whiskerLeft]
  simpa only [← Category.assoc, hl, hr] using
    congrArg (fun f => lift (lift t⁻¹ s⁻¹) y ≫ f) hmul

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.RetainedSubgroupOrbitChartAction
