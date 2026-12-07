import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! The whole unit fibres of a isomorphism, with both maps
and group diagrams. No reducedness,flatness or kernel certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupKernelSourceIso
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G G' H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj G'] [GrpObj H]
  (f : G ⟶ H) (g : G' ⟶ H) [IsMonHom f] [IsMonHom g]
  (e : G ≅ G') [IsMonHom e.hom] (h : e.hom ≫ g = f)
local instance invGroup : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
local instance schemeKernelGroup : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
local instance targetGroup : GrpObj (GroupSchemeKernel.object g) := GroupSchemeKernel.groupObject g

def hom : GroupSchemeKernel.object f ⟶ GroupSchemeKernel.object g :=
  GroupSchemeKernel.lift g (GroupSchemeKernel.inclusion f ≫ e.hom) (by
    rw [Category.assoc,h,GroupSchemeKernel.inclusion_identity])
def inv : GroupSchemeKernel.object g ⟶ GroupSchemeKernel.object f :=
  GroupSchemeKernel.lift f (GroupSchemeKernel.inclusion g ≫ e.inv) (by
    rw [← h]
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using GroupSchemeKernel.inclusion_identity g)

theorem hom_inclusion : hom f g e h ≫ GroupSchemeKernel.inclusion g =
    GroupSchemeKernel.inclusion f ≫ e.hom := GroupSchemeKernel.lift_inclusion _ _ _
theorem inv_inclusion : inv f g e h ≫ GroupSchemeKernel.inclusion f =
    GroupSchemeKernel.inclusion g ≫ e.inv := GroupSchemeKernel.lift_inclusion _ _ _

def iso : GroupSchemeKernel.object f ≅ GroupSchemeKernel.object g where
  hom := hom f g e h
  inv := inv f g e h
  hom_inv_id := by
    letI := GroupSchemeKernel.inclusion_mono f
    apply (cancel_mono (GroupSchemeKernel.inclusion f)).mp
    rw [Category.assoc,inv_inclusion,← Category.assoc,hom_inclusion,Category.assoc,
      Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    letI := GroupSchemeKernel.inclusion_mono g
    apply (cancel_mono (GroupSchemeKernel.inclusion g)).mp
    rw [Category.assoc,hom_inclusion,← Category.assoc,inv_inclusion,Category.assoc,
      Iso.inv_hom_id,Category.comp_id,Category.id_comp]

/-- Both whole kernel iso directions satisfy both group diagrams. -/
theorem iso_groups : IsMonHom (iso f g e h).hom ∧ IsMonHom (iso f g e h).inv := by
  letI := GroupSchemeKernel.inclusion_isMonHom f
  letI := GroupSchemeKernel.inclusion_isMonHom g
  exact ⟨GroupSchemeKernel.lift_isMonHom _ _ _,GroupSchemeKernel.lift_isMonHom _ _ _⟩

include h in
/-- Same whole kernel,under the iso,is still the full
unit pullback. It is not replaced by an isomorphic unnamed subgroup. -/
theorem isPullback :
    IsPullback (GroupSchemeKernel.inclusion f ≫ e.hom) (toUnit _) g η[H] := by
  exact (IsPullback.of_hasPullback f η[H]).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by
      change pullback.fst f η[H] ≫ e.hom =
        𝟙 (pullback f η[H]) ≫ pullback.fst f η[H] ≫ e.hom
      exact (Category.id_comp (pullback.fst f η[H] ≫ e.hom)).symm)
    (by apply Subsingleton.elim)
    (by simpa using h.symm) (by simp)
end LocalDensityMass.GroupKernelSourceIso
