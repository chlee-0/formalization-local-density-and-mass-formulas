import LocalDensityMass.Geometry.Kernel.Unipotence.QuotientBorelFlagFaithfulTriangularKernel
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonalGroup

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace LocalDensityMass.TriangularCharacters
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  {d N : ℕ} (b : Basis (Fin d) k V) (c : Basis (Fin N) k V)
  (r : SchemeLinear.Representation G b)
  (ht : ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G),
    TriangularPoints.upper (arrays G b c r X p).matrix ∧
    TriangularPoints.upper (arrays G b c r X p).inverse)
local instance imageScalarGroup : GrpObj (Unitriangular.glObject k 1) := NaiveOrthogonal.groupObject 0
local notation "χ" => character G b c r ht
local instance imageCharacterGroup (i : Fin N) : IsMonHom (χ i) := character_isMonHom G b c r ht i
local instance imageGroup : GrpObj (AffineEtaleReduction.affine (A := k) (UnitCharacterImage.algebra G χ)) :=
  UnitCharacterImage.group G χ
local notation "q" => UnitCharacterImage.projection G χ
local instance imageProjectionGroup : IsMonHom q := UnitCharacterImage.projection_group G χ
local instance imageKernelGroup : GrpObj (GroupSchemeKernel.object q) := GroupSchemeKernel.groupObject q
local notation "J" => jointKernel G b c r ht
local instance imageJointGroup : GrpObj (J).object := (J).group
local instance imageUTGroup : GrpObj (Unitriangular.object k N) := Unitriangular.groupObject k N

/-- SAME whole character fibre, now for any actual triangular representation. -/
theorem image_kernel_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) :
    p ≫ q = 1 ↔ ∃! z : X ⟶ (J).object, z ≫ (J).inclusion = p := by
  have h := UnitCharacterImage.unit_fibre_iff G χ X p
  rw [MonObj.one_comp] at h
  rw [h,jointKernel_lift_iff G b c r ht X p]
  exact forall_congr' (fun i => character_identity_iff G b c r ht i X p)

/-- BOTH native whole-kernel inclusions determine an actual GROUP Iso. -/
theorem image_kernel_iso :
    ∃ e : GroupSchemeKernel.object q ≅ (J).object,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (J).inclusion = GroupSchemeKernel.inclusion q ∧
      e.inv ≫ GroupSchemeKernel.inclusion q = (J).inclusion := by
  let : IsMonHom (J).inclusion := (J).isMonHom
  let : IsClosedImmersion (J).inclusion.left := (J).closed
  let : Mono (J).inclusion := Over.mono_of_mono_left _
  let : IsMonHom (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_isMonHom q
  let : Mono (GroupSchemeKernel.inclusion q) := GroupSchemeKernel.inclusion_mono q
  obtain ⟨f,hf,_⟩ := (image_kernel_iff G b c r ht _ (GroupSchemeKernel.inclusion q)).mp
    (GroupSchemeKernel.inclusion_identity q)
  have hunit : (J).inclusion ≫ q = 1 := by
    apply (image_kernel_iff G b c r ht _ _).mpr
    refine ⟨𝟙 _,Category.id_comp _,?_⟩
    intro z hz
    exact (cancel_mono (J).inclusion).mp (hz.trans (Category.id_comp _).symm)
  let g := GroupSchemeKernel.lift q (J).inclusion hunit
  have hg : g ≫ GroupSchemeKernel.inclusion q = (J).inclusion := GroupSchemeKernel.lift_inclusion _ _ _
  let : IsMonHom g := GroupSchemeKernel.lift_isMonHom _ _ _
  let : IsMonHom f := GroupSchemeKernel.factor_isMonHom (J).inclusion (GroupSchemeKernel.inclusion q) f hf
  have hfg : f ≫ g = 𝟙 _ := by
    apply (cancel_mono (GroupSchemeKernel.inclusion q)).mp
    rw [Category.assoc,hg,hf,Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply (cancel_mono (J).inclusion).mp
    rw [Category.assoc,hf,hg,Category.id_comp]
  exact ⟨⟨f,g,hfg,hgf⟩,inferInstance,inferInstance,hf,hg⟩

/-- Transport the actual CLOSED UT factor through that WHOLE group Iso. -/
theorem image_kernel_closed_factor [IsClosedImmersion r.morphism.left] :
    ∃ e : GroupSchemeKernel.object q ≅ (J).object,
    ∃ f : GroupSchemeKernel.object q ⟶ Unitriangular.object k N,
      IsMonHom e.hom ∧ IsMonHom e.inv ∧
      e.hom ≫ (J).inclusion = GroupSchemeKernel.inclusion q ∧
      e.inv ≫ GroupSchemeKernel.inclusion q = (J).inclusion ∧
      f = e.hom ≫ jointUnitriangularMorphism G b c r ht ∧
      IsClosedImmersion f.left ∧ IsMonHom f ∧
      f ≫ Unitriangular.inclusion k N =
        (GroupSchemeKernel.inclusion q ≫ r.morphism) ≫ (LoweringBasis.schemeConjugateIso b c).hom ∧
      ∀ (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ GroupSchemeKernel.object q),
        (Unitriangular.schemePointsMulEquiv k N X (p ≫ f)).val =
          arrays G b c r X (p ≫ GroupSchemeKernel.inclusion q) := by
  obtain ⟨e,he,hi,hf,hg⟩ := image_kernel_iso G b c r ht
  let : IsMonHom e.hom := he
  let : IsClosedImmersion (jointUnitriangularMorphism G b c r ht).left :=
    jointUnitriangularMorphism_closed G b c r ht
  let : IsMonHom (jointUnitriangularMorphism G b c r ht) := jointUnitriangularMorphism_isMonHom G b c r ht
  refine ⟨e,e.hom ≫ jointUnitriangularMorphism G b c r ht,he,hi,hf,hg,rfl,?_,inferInstance,?_,?_⟩
  · change IsClosedImmersion (e.hom.left ≫ (jointUnitriangularMorphism G b c r ht).left)
    infer_instance
  · rw [Category.assoc,jointUnitriangularMorphism_triangle,← Category.assoc,← Category.assoc,hf]
  · intro X p
    rw [← Category.assoc]
    have h := congrArg Subtype.val (jointUnitriangularMorphism_points G b c r ht X (p ≫ e.hom))
    change _ = arrays G b c r X ((p ≫ e.hom) ≫ (J).inclusion) at h
    simpa only [Category.assoc,hf] using h

/-- The whole diagonal kernel embeds as a closed subgroup of the unitriangular group. -/
theorem image_kernel_hasClosedGroupEmbedding [IsClosedImmersion r.morphism.left] :
    Unitriangular.HasClosedGroupEmbedding (GroupSchemeKernel.object q) := by
  obtain ⟨e, f, _, _, _, _, _, hclosed, hgroup, _⟩ :=
    image_kernel_closed_factor G b c r ht
  exact ⟨N, f, hclosed, hgroup⟩

end LocalDensityMass.TriangularCharacters
