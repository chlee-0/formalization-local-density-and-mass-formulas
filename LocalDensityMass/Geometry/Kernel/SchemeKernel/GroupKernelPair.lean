import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! The kernel-pair isomorphism of a group scheme morphism,
with both projections and all-test right-coset differences. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupKernelPair
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]
local instance kernelGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
local instance kernelInclusionHom : IsMonHom (GroupSchemeKernel.inclusion f) :=
  GroupSchemeKernel.inclusion_isMonHom f
local instance kernelInclusionMono : Mono (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_mono f

abbrev object := pullback f f

/-- The right-coset difference of the two kernel-pair projections. -/
def difference : object f ⟶ G := (pullback.fst f f)⁻¹ * pullback.snd f f

theorem difference_identity : difference f ≫ f = 1 := by
  change GroupSchemeKernel.pointHom f _ ((pullback.fst f f)⁻¹ * pullback.snd f f) = 1
  rw [map_mul,map_inv]
  change (pullback.fst f f ≫ f)⁻¹ * (pullback.snd f f ≫ f) = 1
  rw [pullback.condition,inv_mul_cancel]

/-- The kernel lift is constructed from its unit equation. -/
def differenceLift : object f ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (difference f) (difference_identity f)
theorem differenceLift_inclusion : differenceLift f ≫ GroupSchemeKernel.inclusion f = difference f :=
  GroupSchemeKernel.lift_inclusion _ _ _

/-- Right translation sends (g,u) to (g,g*u) in the whole fibre product. -/
def toPair : G ⊗ GroupSchemeKernel.object f ⟶ object f :=
  pullback.lift (fst _ _) (fst _ _ * (snd _ _ ≫ GroupSchemeKernel.inclusion f)) (by
    rw [MonObj.mul_comp,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one,mul_one])

theorem toPair_fst : toPair f ≫ pullback.fst f f = fst _ _ := pullback.lift_fst _ _ _
theorem toPair_snd : toPair f ≫ pullback.snd f f =
    fst _ _ * (snd _ _ ≫ GroupSchemeKernel.inclusion f) := pullback.lift_snd _ _ _

/-- Inverse retains the first projection and the lifted right difference. -/
def fromPair : object f ⟶ G ⊗ GroupSchemeKernel.object f :=
  lift (pullback.fst f f) (differenceLift f)
theorem fromPair_fst : fromPair f ≫ fst _ _ = pullback.fst f f := lift_fst _ _
theorem fromPair_snd : fromPair f ≫ snd _ _ = differenceLift f := lift_snd _ _

theorem fromPair_difference : fromPair f ≫ (snd _ _ ≫ GroupSchemeKernel.inclusion f) = difference f := by
  rw [← Category.assoc,fromPair_snd,differenceLift_inclusion]

/-- Both projections give a scheme isomorphism, without
point density, reducedness, flatness or any quotient certificate. -/
def iso : G ⊗ GroupSchemeKernel.object f ≅ object f where
  hom := toPair f
  inv := fromPair f
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
      rw [Category.id_comp,Category.assoc,Category.assoc,fromPair_difference]
      rw [difference,MonObj.comp_mul,GrpObj.comp_inv,toPair_fst,toPair_snd]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · rw [Category.assoc,toPair_snd,MonObj.comp_mul,fromPair_fst,
        ← Category.assoc,fromPair_snd,differenceLift_inclusion,difference,Category.id_comp]
      exact mul_inv_cancel_left _ _

/-- An arbitrary pair with equal pi values differs by a UNIQUE whole kernel point. -/
theorem unique_difference (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ G)
    (h : p ≫ f = q ≫ f) :
    ∃! u : X ⟶ GroupSchemeKernel.object f, p * (u ≫ GroupSchemeKernel.inclusion f) = q := by
  have hd : (p⁻¹ * q) ≫ f = 1 := by
    change GroupSchemeKernel.pointHom f X (p⁻¹ * q) = 1
    rw [map_mul,map_inv]
    change (p ≫ f)⁻¹ * (q ≫ f) = 1
    rw [h,inv_mul_cancel]
  refine ⟨GroupSchemeKernel.lift f (p⁻¹*q) hd,?_,?_⟩
  · change p * (GroupSchemeKernel.lift f (p⁻¹*q) hd ≫ GroupSchemeKernel.inclusion f) = q
    rw [GroupSchemeKernel.lift_inclusion,mul_inv_cancel_left]
  · intro u hu
    apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
    rw [GroupSchemeKernel.lift_inclusion]
    exact (eq_inv_mul_iff_mul_eq).mpr hu

/-- The pullback cover carries a lift of ANY target scheme point. -/
def cover {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H) := pullback f q
def coverMap {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H) : cover f q ⟶ X := pullback.snd f q
def coverLift {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H) : cover f q ⟶ G := pullback.fst f q

omit [GrpObj G] [GrpObj H] [IsMonHom f] in
theorem cover_triangle {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H) :
    coverLift f q ≫ f = coverMap f q ≫ q := pullback.condition

omit [GrpObj G] [GrpObj H] [IsMonHom f] in
theorem cover_isPullback {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H) :
    IsPullback (coverLift f q).left (coverMap f q).left f.left q.left :=
  (IsPullback.of_hasPullback f q).map (Over.forget _)

omit [GrpObj G] [GrpObj H] [IsMonHom f] in
/-- Genuine fppf-local lifting, not global surjectivity on arbitrary scheme points. -/
theorem cover_fppf {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ H)
    (hf : Flat f.left) (hs : Surjective f.left) (hp : LocallyOfFinitePresentation f.left) :
    Flat (coverMap f q).left ∧ Surjective (coverMap f q).left ∧
      LocallyOfFinitePresentation (coverMap f q).left :=
  ⟨MorphismProperty.of_isPullback (P := @Flat) (cover_isPullback f q) hf,
    MorphismProperty.of_isPullback (P := @Surjective) (cover_isPullback f q) hs,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (cover_isPullback f q) hp⟩

end LocalDensityMass.GroupKernelPair
