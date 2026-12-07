import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Whole kernel comparison through a target group mono, with both
inverse maps and inclusion triangles. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupKernelMonoTarget
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {N H T : Over (NaiveOrthogonal.Base (A := k))} [GrpObj N] [GrpObj H] [GrpObj T]
  (q : N ⟶ H) [IsMonHom q] (j : H ⟶ T) [IsMonHom j] [Mono j]
  (f : N ⟶ T) [IsMonHom f] (h : q ≫ j = f)
local instance firstGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local instance secondGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f

def hom : GroupSchemeKernel.object q ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (GroupSchemeKernel.inclusion q) (by
    rw [← h,← Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.one_comp])
def inv : GroupSchemeKernel.object f ⟶ GroupSchemeKernel.object q :=
  GroupSchemeKernel.lift q (GroupSchemeKernel.inclusion f) (by
    apply (cancel_mono j).mp
    rw [Category.assoc,h,GroupSchemeKernel.inclusion_identity,MonObj.one_comp])

theorem hom_inclusion : hom q j f h ≫ GroupSchemeKernel.inclusion f = GroupSchemeKernel.inclusion q :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem inv_inclusion : inv q j f h ≫ GroupSchemeKernel.inclusion q = GroupSchemeKernel.inclusion f :=
  GroupSchemeKernel.lift_inclusion _ _ _

def iso : GroupSchemeKernel.object q ≅ GroupSchemeKernel.object f where
  hom := hom q j f h
  inv := inv q j f h
  hom_inv_id := by
    letI := GroupSchemeKernel.inclusion_mono q
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    rw [Category.assoc,inv_inclusion,hom_inclusion,Category.id_comp]
  inv_hom_id := by
    letI := GroupSchemeKernel.inclusion_mono f
    apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
    rw [Category.assoc,hom_inclusion,inv_inclusion,Category.id_comp]

theorem iso_groups : IsMonHom (iso q j f h).hom ∧ IsMonHom (iso q j f h).inv := by
  letI := GroupSchemeKernel.inclusion_isMonHom q
  letI := GroupSchemeKernel.inclusion_isMonHom f
  exact ⟨GroupSchemeKernel.lift_isMonHom _ _ _,GroupSchemeKernel.lift_isMonHom _ _ _⟩
end LocalDensityMass.GroupKernelMonoTarget
