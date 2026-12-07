import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair

/-! Mixed kernel pairs and their compatibility with the same self
kernel pair. Whole kernels and arbitrary scheme tests are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GroupMixedKernelPair
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H D : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H] [GrpObj D]
  (f : G ⟶ H) (g : H ⟶ D) [IsMonHom f] [IsMonHom g]
local instance compositeHom : IsMonHom (f ≫ g) := inferInstance
local instance mixedKernelGroup : GrpObj (GroupSchemeKernel.object g) := GroupSchemeKernel.groupObject g
local instance mixedKernelMono : Mono (GroupSchemeKernel.inclusion g) := GroupSchemeKernel.inclusion_mono g
local instance compositeKernelGroup : GrpObj (GroupSchemeKernel.object (f ≫ g)) :=
  GroupSchemeKernel.groupObject (f ≫ g)

abbrev object := pullback (f ≫ g) g

/-- Right difference in H of the two mixed projections. -/
def difference : object f g ⟶ H := (pullback.fst (f ≫ g) g ≫ f)⁻¹ * pullback.snd (f ≫ g) g

theorem difference_identity : difference f g ≫ g = 1 := by
  rw [difference,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,pullback.condition,inv_mul_cancel]

def differenceLift : object f g ⟶ GroupSchemeKernel.object g :=
  GroupSchemeKernel.lift g (difference f g) (difference_identity f g)
theorem differenceLift_inclusion : differenceLift f g ≫ GroupSchemeKernel.inclusion g = difference f g :=
  GroupSchemeKernel.lift_inclusion _ _ _

/-- (a,m) maps to (a,f(a)m),with no flatness assumption. -/
def toPair : G ⊗ GroupSchemeKernel.object g ⟶ object f g :=
  pullback.lift (fst _ _) ((fst _ _ ≫ f) * (snd _ _ ≫ GroupSchemeKernel.inclusion g)) (by
    simp only [MonObj.mul_comp,Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one,mul_one])
theorem toPair_fst : toPair f g ≫ pullback.fst (f ≫ g) g = fst _ _ := pullback.lift_fst _ _ _
theorem toPair_snd : toPair f g ≫ pullback.snd (f ≫ g) g =
    (fst _ _ ≫ f) * (snd _ _ ≫ GroupSchemeKernel.inclusion g) := pullback.lift_snd _ _ _

def fromPair : object f g ⟶ G ⊗ GroupSchemeKernel.object g :=
  lift (pullback.fst (f ≫ g) g) (differenceLift f g)
theorem fromPair_fst : fromPair f g ≫ fst _ _ = pullback.fst (f ≫ g) g := lift_fst _ _
theorem fromPair_snd : fromPair f g ≫ snd _ _ = differenceLift f g := lift_snd _ _
theorem fromPair_difference : fromPair f g ≫ (snd _ _ ≫ GroupSchemeKernel.inclusion g) = difference f g := by
  rw [← Category.assoc,fromPair_snd,differenceLift_inclusion]

/-- Both inverse equations on the entire schemes. This is a scheme iso;
no claim that this translation coordinate map is a group homomorphism. -/
def iso : G ⊗ GroupSchemeKernel.object g ≅ object f g where
  hom := toPair f g
  inv := fromPair f g
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,fromPair_fst,toPair_fst,Category.id_comp]
    · apply (cancel_mono (GroupSchemeKernel.inclusion g)).mp
      rw [Category.id_comp,Category.assoc,Category.assoc,fromPair_difference]
      rw [difference,MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,toPair_fst,toPair_snd]
      exact inv_mul_cancel_left _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPair_fst,fromPair_fst,Category.id_comp]
    · rw [Category.assoc,toPair_snd,MonObj.comp_mul,← Category.assoc,fromPair_fst,
        ← Category.assoc,fromPair_snd,differenceLift_inclusion,difference,Category.id_comp]
      exact mul_inv_cancel_left _ _

/-- Whole kernel map from the commuting composite, not a kernel certificate. -/
def kernelMap : GroupSchemeKernel.object (f ≫ g) ⟶ GroupSchemeKernel.object g :=
  GroupSchemeKernel.lift g (GroupSchemeKernel.inclusion (f ≫ g) ≫ f) (by
    rw [Category.assoc,GroupSchemeKernel.inclusion_identity])
theorem kernelMap_inclusion : kernelMap f g ≫ GroupSchemeKernel.inclusion g =
    GroupSchemeKernel.inclusion (f ≫ g) ≫ f := GroupSchemeKernel.lift_inclusion _ _ _

theorem kernelMap_isMonHom : IsMonHom (kernelMap f g) := by
  letI := GroupSchemeKernel.inclusion_isMonHom (f ≫ g)
  exact GroupSchemeKernel.lift_isMonHom g (GroupSchemeKernel.inclusion (f ≫ g) ≫ f) _

/-- The self-pair maps to the mixed pair by the (id,f) map. -/
def selfToMixed : GroupKernelPair.object (f ≫ g) ⟶ object f g :=
  pullback.lift (pullback.fst (f ≫ g) (f ≫ g))
    (pullback.snd (f ≫ g) (f ≫ g) ≫ f) (by rw [Category.assoc,pullback.condition])
theorem selfToMixed_fst : selfToMixed f g ≫ pullback.fst (f ≫ g) g =
    pullback.fst (f ≫ g) (f ≫ g) := pullback.lift_fst _ _ _
theorem selfToMixed_snd : selfToMixed f g ≫ pullback.snd (f ≫ g) g =
    pullback.snd (f ≫ g) (f ≫ g) ≫ f := pullback.lift_snd _ _ _

def productMap : G ⊗ GroupSchemeKernel.object (f ≫ g) ⟶ G ⊗ GroupSchemeKernel.object g :=
  lift (fst _ _) (snd _ _ ≫ kernelMap f g)
theorem productMap_fst : productMap f g ≫ fst _ _ = fst _ _ := lift_fst _ _
theorem productMap_snd : productMap f g ≫ snd _ _ = snd _ _ ≫ kernelMap f g := lift_snd _ _

/-- The entire mixed/self square commutes with its kernel map.
No point-density argument or coordinate-injection certificate. -/
theorem self_square :
    (GroupKernelPair.iso (f ≫ g)).hom ≫ selfToMixed f g = productMap f g ≫ (iso f g).hom := by
  change GroupKernelPair.toPair (f ≫ g) ≫ selfToMixed f g = productMap f g ≫ toPair f g
  apply pullback.hom_ext
  · rw [Category.assoc,selfToMixed_fst,GroupKernelPair.toPair_fst,
      Category.assoc,toPair_fst,productMap_fst]
  · rw [Category.assoc,selfToMixed_snd,← Category.assoc,GroupKernelPair.toPair_snd,MonObj.mul_comp]
    have hfst : productMap f g ≫ (fst G (GroupSchemeKernel.object g) ≫ f) =
        fst G (GroupSchemeKernel.object (f ≫ g)) ≫ f := by
      rw [← Category.assoc,productMap_fst]
    have hsnd : productMap f g ≫ (snd G (GroupSchemeKernel.object g) ≫ GroupSchemeKernel.inclusion g) =
        snd G (GroupSchemeKernel.object (f ≫ g)) ≫ (GroupSchemeKernel.inclusion (f ≫ g) ≫ f) := by
      rw [← Category.assoc,productMap_snd,Category.assoc,kernelMap_inclusion]
    simp only [Category.assoc,toPair_snd,MonObj.comp_mul,hfst,hsnd]

/-- The inverse coordinate square is derived from both inverse equations. -/
theorem self_square_inverse : selfToMixed f g ≫ (iso f g).inv =
    (GroupKernelPair.iso (f ≫ g)).inv ≫ productMap f g := by
  apply (cancel_epi (GroupKernelPair.iso (f ≫ g)).hom).mp
  rw [← Category.assoc,self_square,Category.assoc,Iso.hom_inv_id,Category.comp_id,
    ← Category.assoc,Iso.hom_inv_id,Category.id_comp]

end LocalDensityMass.GroupMixedKernelPair
