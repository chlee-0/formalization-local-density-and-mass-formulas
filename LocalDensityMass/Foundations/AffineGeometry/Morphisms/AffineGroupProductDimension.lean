import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitDimension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! Dimension addition for the binary product of affine finite-type
groups. Its flat projection and whole unit pullback retain both maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineGroupProductDimension
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
variable (G H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [GrpObj H]
open CartesianMonoidalCategory GroupGammaUnitFibre

/-- The product projection, with its group laws. -/
abbrev projection : G ⊗ H ⟶ G := fst G H

/-- The second factor IS the whole projection kernel, not its reduction. -/
def kernelFactorIso : H ≅ kernel (projection G H) where
  hom := pullback.lift (lift (toUnit H ≫ η[G]) (𝟙 H)) (toUnit H)
    (by simp only [projection,lift_fst])
  inv := pullback.fst (projection G H) η[G] ≫ snd G H
  hom_inv_id := by
    change pullback.lift (lift (toUnit H ≫ η[G]) (𝟙 H)) (toUnit H) _ ≫
      (pullback.fst (projection G H) η[G] ≫ snd G H) = 𝟙 H
    rw [← Category.assoc,pullback.lift_fst,lift_snd]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.lift_fst,Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc,lift_fst]
        have ht : (pullback.fst (projection G H) η[G] ≫ snd G H) ≫ toUnit H =
            pullback.snd (projection G H) η[G] := Subsingleton.elim _ _
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ η[G]) ht).trans
            (pullback.condition (f := projection G H) (g := η[G])).symm)
      · simp only [Category.assoc,lift_snd,Category.comp_id]
    · apply Subsingleton.elim

/-- Both factors remain visible in the forward map. -/
theorem kernelFactorIso_hom_inclusion :
    (kernelFactorIso G H).hom ≫ pullback.fst (projection G H) η[G] =
      lift (toUnit H ≫ η[G]) (𝟙 H) := pullback.lift_fst _ _ _

theorem kernelFactorIso_hom_base :
    (kernelFactorIso G H).hom ≫ pullback.snd (projection G H) η[G] = toUnit H :=
  pullback.lift_snd _ _ _

/-- The canonical kernel unit maps to the second-factor unit. -/
theorem kernelFactorIso_inv_unit :
    kernelUnit (projection G H) ≫ (kernelFactorIso G H).inv = η[H] := by
  change kernelUnit (projection G H) ≫
    (pullback.fst (projection G H) η[G] ≫ snd G H) = η[H]
  have hi : kernelUnit (projection G H) ≫ pullback.fst (projection G H) η[G] = η[G ⊗ H] :=
    pullback.lift_fst _ _ _
  rw [← Category.assoc,hi]
  exact IsMonHom.one_hom (snd G H)

/-- Stalk maps at the units, with both ring maps. -/
def kernelFactorUnitStalkEquiv :
    H.left.presheaf.stalk ((unitPoint H).left (UnitFibreScheme.fieldPoint (k := k))) ≃+*
      (kernel (projection G H)).left.presheaf.stalk
        ((kernelUnit (projection G H)).left (UnitFibreScheme.fieldPoint (k := k))) := by
  let x := (kernelUnit (projection G H)).left (UnitFibreScheme.fieldPoint (k := k))
  let i := (Over.forget (NaiveOrthogonal.Base (A := k))).mapIso (kernelFactorIso G H).symm
  have hp : i.hom x = (unitPoint H).left (UnitFibreScheme.fieldPoint (k := k)) :=
    congrArg (fun q : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ H =>
      q.left (UnitFibreScheme.fieldPoint (k := k))) (kernelFactorIso_inv_unit G H)
  let e := (asIso (i.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact (H.left.presheaf.stalkCongr (.of_eq hp.symm)).commRingCatIsoToRingEquiv.trans e

variable [IsAffine G.left] [IsAffine H.left]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]

/-- Binary pullback geometry, from the structure morphisms. -/
theorem tensor_geometry : IsAffine (G ⊗ H).left ∧ LocallyOfFiniteType (G ⊗ H).hom := by
  letI : IsAffine ((𝟭 Scheme).obj G.left) := inferInstanceAs (IsAffine G.left)
  letI : IsAffine ((𝟭 Scheme).obj H.left) := inferInstanceAs (IsAffine H.left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := k))).obj G.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := k)))
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  change IsAffine (pullback G.hom H.hom) ∧
    LocallyOfFiniteType (pullback.fst G.hom H.hom ≫ G.hom)
  exact ⟨inferInstance,inferInstance⟩

/-- Over the base field, the structure map is flat and so is its base change. -/
theorem projection_flat : Flat (projection G H).left := by
  letI : Flat H.hom := inferInstance
  change Flat (pullback.fst G.hom H.hom)
  infer_instance

/-- Binary dimension addition without Smooth/reducedness/purity certificates. -/
theorem dimension_add :
    topologicalKrullDim (G ⊗ H).left = topologicalKrullDim G.left + topologicalKrullDim H.left := by
  letI := (tensor_geometry G H).1
  letI := (tensor_geometry G H).2
  have h := kernel_nativeUnitStalk_dimension_add (projection G H) (projection_flat G H)
  have hk := (ringKrullDim_eq_of_ringEquiv (kernelFactorUnitStalkEquiv G H)).symm
  rw [hk,← scheme_dimension_eq_unit (G ⊗ H),← scheme_dimension_eq_unit G,
    ← scheme_dimension_eq_unit H] at h
  exact h
end LocalDensityMass.AffineGroupProductDimension
