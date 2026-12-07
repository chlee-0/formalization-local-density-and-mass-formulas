import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! A genuine section splits a commutative group scheme with its literal
whole kernel; all identities are categorical and apply on every test. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SplitCommutativeGroupScheme
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H] [IsCommMonObj G]
  (f : G ⟶ H) [IsMonHom f] (s : H ⟶ G) [IsMonHom s] (hs : s ≫ f = 𝟙 H)
local instance splitKernelGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
local instance splitKernelMono : Mono (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_mono f
local instance splitKernelHom : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f

def difference : G ⟶ G := 𝟙 G * (f ≫ s)⁻¹

theorem difference_isMonHom : IsMonHom (difference f s) := by
  change IsMonHom (lift (𝟙 G) ((f ≫ s) ≫ ι[G]) ≫ μ[G])
  infer_instance

omit [IsMonHom s] in
include hs in
theorem difference_identity : difference f s ≫ f = 1 := by
  rw [difference,MonObj.mul_comp,GrpObj.inv_comp,Category.id_comp,Category.assoc,hs,Category.comp_id,mul_inv_cancel]

def retract : G ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (difference f s) (difference_identity f s hs)

omit [IsMonHom s] in
theorem retract_inclusion : retract f s hs ≫ GroupSchemeKernel.inclusion f = difference f s :=
  GroupSchemeKernel.lift_inclusion _ _ _

theorem retract_isMonHom : IsMonHom (retract f s hs) := by
  letI := difference_isMonHom f s
  exact GroupSchemeKernel.lift_isMonHom _ _ _

def multiplication : GroupSchemeKernel.object f ⊗ H ⟶ G :=
  (fst _ _ ≫ GroupSchemeKernel.inclusion f) * (snd _ _ ≫ s)

theorem multiplication_isMonHom : IsMonHom (multiplication f s) := by
  change IsMonHom (lift (fst _ _ ≫ GroupSchemeKernel.inclusion f) (snd _ _ ≫ s) ≫ μ[G])
  infer_instance

omit [IsCommMonObj G] [IsMonHom s] in
include hs in
theorem multiplication_projection : multiplication f s ≫ f = snd _ _ := by
  rw [multiplication,MonObj.mul_comp,Category.assoc,GroupSchemeKernel.inclusion_identity,
    MonObj.comp_one,Category.assoc,hs,Category.comp_id,one_mul]

def iso : GroupSchemeKernel.object f ⊗ H ≅ G where
  hom := multiplication f s
  inv := lift (retract f s hs) f
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,Category.id_comp]
      apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
      rw [Category.assoc,retract_inclusion,difference,MonObj.comp_mul,GrpObj.comp_inv,
        Category.comp_id,← Category.assoc,multiplication_projection f s hs,multiplication]
      exact mul_inv_cancel_right _ _
    · simp only [Category.assoc,lift_snd,Category.id_comp,multiplication_projection f s hs]
  inv_hom_id := by
    rw [multiplication,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_fst,lift_snd,
      retract_inclusion,difference,mul_assoc,inv_mul_cancel,mul_one]

theorem iso_group : IsMonHom (iso f s hs).hom ∧ IsMonHom (iso f s hs).inv := by
  letI := multiplication_isMonHom f s
  constructor
  · exact multiplication_isMonHom f s
  · letI : IsMonHom (iso f s hs).hom := multiplication_isMonHom f s
    infer_instance
end LocalDensityMass.SplitCommutativeGroupScheme
