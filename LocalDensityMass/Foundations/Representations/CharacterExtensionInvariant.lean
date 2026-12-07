import LocalDensityMass.Foundations.Representations.WholeCharacterIntersection
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelMonoTarget
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

/-! The explicit chosen-stage induction property. No assertion that arbitrary
intersections already have it. The next kernel comparison transports
characters through both group directions before composing extensions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.CharacterExtensionInvariant
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
open WholeCharacterIntersection

/-- Every stage group character has an extension to same G. -/
def Extends (N : Stage G) : Prop :=
  letI := N.group
  ∀ (φ : N.object ⟶ AdditiveGroupScheme.object k) [IsMonHom φ],
    ∃ χ : G ⟶ AdditiveGroupScheme.object k, IsMonHom χ ∧ N.inclusion ≫ χ = φ

theorem top_extends : Extends (top G) := by
  intro φ hφ
  exact ⟨φ,hφ,Category.id_comp φ⟩

variable (N : Stage G)
local instance ownStage : GrpObj N.object := N.group
local instance ownInclusion : IsMonHom N.inclusion := N.isMonHom
variable (χ : Character G)
local instance ownCharacter : IsMonHom χ.1 := χ.2
variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  (q : N.object ⟶ H) [IsMonHom q]
  (j : H ⟶ AdditiveGroupScheme.object k) [IsMonHom j] [Mono j]
  (h : q ≫ j = N.inclusion ≫ χ.1)

/-- Whole first-image kernel and next character cut have
both group inverse maps and entire stage inclusion triangles. -/
theorem comparison :
    letI := GroupSchemeKernel.groupObject q
    letI : GrpObj (GroupSchemeKernel.object (N.inclusion ≫ χ.1)) :=
      GroupSchemeKernel.groupObject (N.inclusion ≫ χ.1)
    IsMonHom (GroupKernelMonoTarget.iso q j (N.inclusion ≫ χ.1) h).hom ∧
      IsMonHom (GroupKernelMonoTarget.iso q j (N.inclusion ≫ χ.1) h).inv ∧
      (GroupKernelMonoTarget.iso q j (N.inclusion ≫ χ.1) h).hom ≫ projection N χ =
        GroupSchemeKernel.inclusion q ∧
      (GroupKernelMonoTarget.iso q j (N.inclusion ≫ χ.1) h).inv ≫ GroupSchemeKernel.inclusion q =
        projection N χ := by
  letI := GroupSchemeKernel.groupObject q
  letI : GrpObj (GroupSchemeKernel.object (N.inclusion ≫ χ.1)) :=
    GroupSchemeKernel.groupObject (N.inclusion ≫ χ.1)
  exact ⟨(GroupKernelMonoTarget.iso_groups q j _ h).1,
    (GroupKernelMonoTarget.iso_groups q j _ h).2,
    GroupKernelMonoTarget.hom_inclusion q j _ h,GroupKernelMonoTarget.inv_inclusion q j _ h⟩

include j h in
/-- The legitimate preceding-stage induction hypothesis and whole-kernel extension imply the same property on the next cut. -/
theorem cut_extends (hN : Extends N)
    (hK : letI := GroupSchemeKernel.groupObject q
      ∀ (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object k) [IsMonHom φ],
        ∃ ψ : N.object ⟶ AdditiveGroupScheme.object k,
          IsMonHom ψ ∧ GroupSchemeKernel.inclusion q ≫ ψ = φ) :
    Extends (cut N χ) := by
  letI := GroupSchemeKernel.groupObject q
  letI : GrpObj (GroupSchemeKernel.object (N.inclusion ≫ χ.1)) :=
    GroupSchemeKernel.groupObject (N.inclusion ≫ χ.1)
  let e := GroupKernelMonoTarget.iso q j (N.inclusion ≫ χ.1) h
  letI : IsMonHom e.hom := (comparison N χ q j h).1
  letI : IsMonHom e.inv := (comparison N χ q j h).2.1
  dsimp only [Extends,cut]
  intro φ hφ
  obtain ⟨ψ,hψ,hψr⟩ := hK (e.hom ≫ φ)
  letI : IsMonHom ψ := hψ
  obtain ⟨ξ,hξ,hξr⟩ := hN ψ
  refine ⟨ξ,hξ,?_⟩
  change (GroupSchemeKernel.inclusion (N.inclusion ≫ χ.1) ≫ N.inclusion) ≫ ξ = φ
  rw [Category.assoc,hξr,← GroupKernelMonoTarget.inv_inclusion q j (N.inclusion ≫ χ.1) h,
    Category.assoc,hψr]
  change e.inv ≫ (e.hom ≫ φ) = φ
  rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

omit N χ H [GrpObj H] q [IsMonHom q] j [IsMonHom j] [Mono j] h in
/-- The coordinate map of zero is the Ga unit morphism. -/
theorem primitive_map_zero (R : Type u) [CommRing R] [Algebra k R]
    [GrpObj (AffineEtaleReduction.affine (A := k) R)] :
    AffinePrimitiveAdditiveMap.map (k := k) R 0 = 1 := by
  apply (AdditiveGroupScheme.schemePointsMulEquiv k _).injective
  change (AdditiveGroupScheme.schemePointsMulEquiv k _ (AffinePrimitiveAdditiveMap.map R 0)).toAdd =
    (AdditiveGroupScheme.schemePointsMulEquiv k _ 1).toAdd
  have h := AffinePrimitiveAdditiveMap.point_value (k := k) R 0
    (AffineEtaleReduction.affine (A := k) R) (𝟙 _)
  simpa only [Category.id_comp,map_zero,AdditiveGroupScheme.schemePoints_one] using h
end LocalDensityMass.CharacterExtensionInvariant
