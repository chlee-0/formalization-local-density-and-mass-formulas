import Mathlib.CategoryTheory.Monoidal.Grp

/-! When two group laws on one object are compared by the identity,
a monoidal functor preserves this identification of underlying objects. -/

noncomputable section

open CategoryTheory

namespace LocalDensityMass.Manuscript.Section05

variable {C D : Type*} [Category C] [CartesianMonoidalCategory C]
  [Category D] [CartesianMonoidalCategory D]

/-- Transfer a group isomorphism along an identity comparison before applying a
monoidal functor, retaining the second isomorphism's underlying arrow. -/
def groupIsoOfMappedIdentity (F : C ⥤ D) [F.Monoidal] {X : C}
    {g g' : GrpObj X} {H : Grp D}
    (i : @Grp.mk C _ _ X g ≅ @Grp.mk C _ _ X g')
    (hi : i.hom.hom.hom = 𝟙 X) (j : F.mapGrp.obj (@Grp.mk C _ _ X g') ≅ H) :
    F.mapGrp.obj (@Grp.mk C _ _ X g) ≅ H := by
  let e : F.obj X ≅ H.X := (Grp.forget D).mapIso j
  let f : F.mapGrp.obj (@Grp.mk C _ _ X g) ⟶ H := F.mapGrp.map i.hom ≫ j.hom
  let j₀ : F.obj X ⟶ H.X := j.hom.hom.hom
  have hmap : F.map i.hom.hom.hom = 𝟙 (F.obj X) :=
    (congrArg (fun k : X ⟶ X => F.map k) hi).trans (CategoryTheory.Functor.map_id F X)
  have hf : f.hom.hom = e.hom := by
    change F.map i.hom.hom.hom ≫ j₀ = j₀
    exact (congrArg (fun k : F.obj X ⟶ F.obj X => k ≫ j₀) hmap).trans
      (Category.id_comp j₀)
  letI hm : @IsMonHom D _ _ (F.obj X) H.X
      (F.mapGrp.obj (@Grp.mk C _ _ X g)).grp.toMonObj H.grp.toMonObj e.hom :=
    hf ▸ f.hom.isMonHom_hom
  exact @Grp.mkIso' D _ _ (F.obj X) H.X e (F.mapGrp.obj (@Grp.mk C _ _ X g)).grp H.grp hm

/-- The inverse of the transported group isomorphism has the underlying arrow. -/
theorem groupIsoOfMappedIdentity_inv (F : C ⥤ D) [F.Monoidal] {X : C}
    {g g' : GrpObj X} {H : Grp D}
    (i : @Grp.mk C _ _ X g ≅ @Grp.mk C _ _ X g')
    (hi : i.hom.hom.hom = 𝟙 X) (j : F.mapGrp.obj (@Grp.mk C _ _ X g') ≅ H) :
    (groupIsoOfMappedIdentity F i hi j).inv.hom.hom = j.inv.hom.hom :=
  rfl

end LocalDensityMass.Manuscript.Section05
