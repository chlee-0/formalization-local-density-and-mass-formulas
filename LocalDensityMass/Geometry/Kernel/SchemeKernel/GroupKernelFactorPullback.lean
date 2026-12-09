import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import Mathlib.CategoryTheory.Limits.Shapes.Connected

/-! Whole kernels of a factor triangle. The comparison is a pullback of the first map, and its entire kernel is the old kernel. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupKernelFactor
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G Q H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj Q] [GrpObj H]
  (p : G ⟶ Q) (q : Q ⟶ H) (f : G ⟶ H) [IsMonHom p] [IsMonHom q] [IsMonHom f]
  (e : p ≫ q = f)
local instance kernelGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
local instance targetKernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance oldKernelGroup : GrpObj (GroupSchemeKernel.object p) := GroupSchemeKernel.groupObject p
local instance inclusionHom : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
local instance targetInclusionHom : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
local instance oldInclusionHom : IsMonHom (GroupSchemeKernel.inclusion p) := GroupSchemeKernel.inclusion_isMonHom p
local instance inclusionMono : Mono (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_mono f
local instance targetInclusionMono : Mono (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_mono q
local instance oldInclusionMono : Mono (GroupSchemeKernel.inclusion p) := GroupSchemeKernel.inclusion_mono p

def comparison : GroupSchemeKernel.object f ⟶ GroupSchemeKernel.object q :=
  GroupSchemeKernel.lift q (GroupSchemeKernel.inclusion f ≫ p) (by
    rw [Category.assoc,e,GroupSchemeKernel.inclusion_identity])
omit [GrpObj G] [IsMonHom p] [IsMonHom f] in
theorem comparison_triangle : comparison p q f e ≫ GroupSchemeKernel.inclusion q =
    GroupSchemeKernel.inclusion f ≫ p := GroupSchemeKernel.lift_inclusion _ _ _
theorem comparison_isMonHom : IsMonHom (comparison p q f e) :=
  GroupSchemeKernel.lift_isMonHom _ _ _
local instance comparisonHom : IsMonHom (comparison p q f e) := comparison_isMonHom p q f e

omit [GrpObj G] [IsMonHom p] [IsMonHom f] in
/-- The comparison square is the first-map pullback. -/
theorem isPullback : IsPullback (GroupSchemeKernel.inclusion f) (comparison p q f e)
    p (GroupSchemeKernel.inclusion q) := by
  have hs : IsPullback (GroupSchemeKernel.inclusion f)
      (comparison p q f e ≫ GroupSchemeKernel.baseProjection q) (p ≫ q) η[H] := by
    rw [e,show comparison p q f e ≫ GroupSchemeKernel.baseProjection q =
      GroupSchemeKernel.baseProjection f from Subsingleton.elim _ _]
    exact IsPullback.of_hasPullback f η[H]
  exact hs.of_bot (comparison_triangle p q f e).symm (IsPullback.of_hasPullback q η[H])
omit [GrpObj G] [IsMonHom p] [IsMonHom f] in
theorem scheme_isPullback : IsPullback (GroupSchemeKernel.inclusion f).left (comparison p q f e).left
    p.left (GroupSchemeKernel.inclusion q).left := (isPullback p q f e).map (Over.forget _)

omit [GrpObj G] [IsMonHom p] [IsMonHom f] in
/-- True whole-scheme base change transfers all cover geometry. -/
theorem comparison_fppf (hp : Flat p.left) (hs : Surjective p.left)
    (hf : LocallyOfFinitePresentation p.left) :
    Flat (comparison p q f e).left ∧ Surjective (comparison p q f e).left ∧
      LocallyOfFinitePresentation (comparison p q f e).left :=
  ⟨MorphismProperty.of_isPullback (P := @Flat) (scheme_isPullback p q f e) hp,
    MorphismProperty.of_isPullback (P := @Surjective) (scheme_isPullback p q f e) hs,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (scheme_isPullback p q f e) hf⟩

/-- The old whole kernel lies in the true restricted kernel. -/
def oldToSource : GroupSchemeKernel.object p ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (GroupSchemeKernel.inclusion p) (by
    rw [← e,← Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.one_comp])
omit [IsMonHom p] in
theorem oldToSource_triangle : oldToSource p q f e ≫ GroupSchemeKernel.inclusion f =
    GroupSchemeKernel.inclusion p := GroupSchemeKernel.lift_inclusion _ _ _
theorem oldToSource_isMonHom : IsMonHom (oldToSource p q f e) := GroupSchemeKernel.lift_isMonHom _ _ _
local instance oldToSourceHom : IsMonHom (oldToSource p q f e) := oldToSource_isMonHom p q f e

omit [IsMonHom p] in
theorem oldToSource_identity : oldToSource p q f e ≫ comparison p q f e = 1 := by
  apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
  rw [Category.assoc,comparison_triangle,← Category.assoc,oldToSource_triangle,
    GroupSchemeKernel.inclusion_identity,MonObj.one_comp]

local instance comparisonKernelGroup : GrpObj (GroupSchemeKernel.object (comparison p q f e)) :=
  GroupSchemeKernel.groupObject _
local instance comparisonKernelInclusionHom : IsMonHom (GroupSchemeKernel.inclusion (comparison p q f e)) :=
  GroupSchemeKernel.inclusion_isMonHom _
local instance comparisonKernelInclusionMono : Mono (GroupSchemeKernel.inclusion (comparison p q f e)) :=
  GroupSchemeKernel.inclusion_mono _

def oldToKernel : GroupSchemeKernel.object p ⟶ GroupSchemeKernel.object (comparison p q f e) :=
  GroupSchemeKernel.lift _ (oldToSource p q f e) (oldToSource_identity p q f e)
theorem oldToKernel_triangle : oldToKernel p q f e ≫ GroupSchemeKernel.inclusion (comparison p q f e) =
    oldToSource p q f e := GroupSchemeKernel.lift_inclusion _ _ _
theorem oldToKernel_isMonHom : IsMonHom (oldToKernel p q f e) := GroupSchemeKernel.lift_isMonHom _ _ _

omit [GrpObj G] [IsMonHom p] [IsMonHom f] in
theorem newKernel_identity :
    (GroupSchemeKernel.inclusion (comparison p q f e) ≫ GroupSchemeKernel.inclusion f) ≫ p = 1 := by
  rw [Category.assoc,← comparison_triangle p q f e,← Category.assoc,
    GroupSchemeKernel.inclusion_identity,MonObj.one_comp]
def kernelToOld : GroupSchemeKernel.object (comparison p q f e) ⟶ GroupSchemeKernel.object p :=
  GroupSchemeKernel.lift p (GroupSchemeKernel.inclusion (comparison p q f e) ≫ GroupSchemeKernel.inclusion f)
    (newKernel_identity p q f e)
omit [IsMonHom f] in
theorem kernelToOld_triangle : kernelToOld p q f e ≫ GroupSchemeKernel.inclusion p =
    GroupSchemeKernel.inclusion (comparison p q f e) ≫ GroupSchemeKernel.inclusion f :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem kernelToOld_isMonHom : IsMonHom (kernelToOld p q f e) := GroupSchemeKernel.lift_isMonHom _ _ _

/-- Both entire inclusion triangles prove the whole kernel group iso. -/
def kernelIso : GroupSchemeKernel.object p ≅ GroupSchemeKernel.object (comparison p q f e) where
  hom := oldToKernel p q f e
  inv := kernelToOld p q f e
  hom_inv_id := by
    apply (cancel_mono (GroupSchemeKernel.inclusion p)).mp
    rw [Category.assoc,kernelToOld_triangle,← Category.assoc,oldToKernel_triangle,
      oldToSource_triangle,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (GroupSchemeKernel.inclusion (comparison p q f e))).mp
    apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
    calc
      ((kernelToOld p q f e ≫ oldToKernel p q f e) ≫
          GroupSchemeKernel.inclusion (comparison p q f e)) ≫ GroupSchemeKernel.inclusion f =
        kernelToOld p q f e ≫ ((oldToKernel p q f e ≫
          GroupSchemeKernel.inclusion (comparison p q f e)) ≫ GroupSchemeKernel.inclusion f) := by
            simp only [Category.assoc]
      _ = kernelToOld p q f e ≫ GroupSchemeKernel.inclusion p := by
        rw [oldToKernel_triangle,oldToSource_triangle]
      _ = GroupSchemeKernel.inclusion (comparison p q f e) ≫ GroupSchemeKernel.inclusion f :=
        kernelToOld_triangle p q f e
      _ = (𝟙 _ ≫ GroupSchemeKernel.inclusion (comparison p q f e)) ≫ GroupSchemeKernel.inclusion f := by
        rw [Category.id_comp]


theorem kernelIso_group : IsMonHom (kernelIso p q f e).hom ∧ IsMonHom (kernelIso p q f e).inv :=
  ⟨oldToKernel_isMonHom p q f e,kernelToOld_isMonHom p q f e⟩

end LocalDensityMass.GroupKernelFactor
