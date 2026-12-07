import Mathlib.GroupTheory.Solvable

/-! A solvable representation kernel reduces subgroup solvability to its
represented image. No faithfulness or image surjectivity is assumed. -/
noncomputable section
universe u v
namespace LocalDensityMass.SolvableRepresentationKernel
variable {G : Type u} {P : Type v} [Group G] [Group P] (f : G →* P)

/-- Restricting the source does not enlarge the kernel. -/
def subgroupKernelHom (H : Subgroup G) : (f.subgroupMap H).ker →* f.ker where
  toFun p := ⟨p.val.val, congrArg Subtype.val p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem subgroupKernelHom_injective (H : Subgroup G) :
    Function.Injective (subgroupKernelHom f H) := by
  intro p q h
  have hv : p.val.val = q.val.val := congrArg (fun z : f.ker => z.val) h
  exact Subtype.ext (Subtype.ext hv)

/-- The image is the subgroup map, including a trivial image/source. -/
theorem subgroup_solvable [Group.IsSolvable f.ker] (H : Subgroup G)
    [Group.IsSolvable (H.map f)] : Group.IsSolvable H := by
  let g := f.subgroupMap H
  letI : Group.IsSolvable g.ker :=
    Group.isSolvable_of_isSolvable_injective (subgroupKernelHom_injective f H)
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g (by
    intro p hp
    exact ⟨⟨p,hp⟩,rfl⟩)

end LocalDensityMass.SolvableRepresentationKernel
