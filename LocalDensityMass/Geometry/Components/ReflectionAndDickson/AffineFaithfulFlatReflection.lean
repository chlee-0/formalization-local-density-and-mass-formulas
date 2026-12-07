import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterDefectDescent

/-! Coordinate faithful flatness reflects whole affine morphism
identities. Tensor/cube covers are constructed from the same top cover.
No point-lifting or reduced-target certificate is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineFaithfulFlatReflection
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k]
variable {E H : Over (NaiveOrthogonal.Base (A := k))} (f : E ⟶ H)

theorem coordinate_injective
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    Function.Injective (NaiveOrthogonal.globalPullback f) := by
  letI : Algebra (NaiveOrthogonal.globalRing H) (NaiveOrthogonal.globalRing E) :=
    (NaiveOrthogonal.globalPullback f).toRingHom.toAlgebra
  letI : Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) (NaiveOrthogonal.globalRing E) := hff
  exact FaithfulSMul.algebraMap_injective _ _

/-- Entire equality in an affine target, not detection by reduced points. -/
theorem hom_ext
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat)
    {Z : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Z.left]
    (p q : H ⟶ Z) (h : f ≫ p = f ≫ q) : p = q := by
  apply (cancel_mono (ComponentAffine.globalIso Z).hom).mp
  apply (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing Z) H).injective
  apply AlgHom.ext
  intro z
  apply coordinate_injective f hff
  have he := congrArg (fun a => (NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing Z) E
    (a ≫ (ComponentAffine.globalIso Z).hom)) z) h
  simpa only [Category.assoc,NaiveOrthogonal.affineOverHomEquiv_comp,AlgHom.comp_apply] using he

/-- The product cover preserves both geometric properties. -/
theorem tensor_cover {F J : Over (NaiveOrthogonal.Base (A := k))} (g : F ⟶ J)
    (hf : Flat f.left) (hs : Surjective f.left) (hg : Flat g.left) (ht : Surjective g.left) :
    Flat (f ⊗ₘ g).left ∧ Surjective (f ⊗ₘ g).left := by
  letI : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ a (_ : IsIso a) => inferInstance)
  exact ⟨FiniteSchemeProductInclusion.tensor_property (@Flat) f g hf hg,
    FiniteSchemeProductInclusion.tensor_property (@Surjective) f g hs ht⟩

theorem cover_coordinates [IsAffine E.left] [IsAffine H.left]
    (hf : Flat f.left) (hs : Surjective f.left) :
    (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat :=
  (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hf,hs⟩

variable [IsAffine E.left] [IsAffine H.left] (hf : Flat f.left) (hs : Surjective f.left)
include hf hs in
theorem pair_coordinates : (NaiveOrthogonal.globalPullback (f ⊗ₘ f)).toRingHom.FaithfullyFlat := by
  letI : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  letI : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  obtain ⟨hF,hS⟩ := tensor_cover f f hf hs hf hs
  exact cover_coordinates (f ⊗ₘ f) hF hS

include hf hs in
theorem cube_coordinates :
    (NaiveOrthogonal.globalPullback (f ⊗ₘ (f ⊗ₘ f))).toRingHom.FaithfullyFlat := by
  letI : IsAffine (E ⊗ E).left := AffineKernelCharacterDefectDescent.product_affine E E
  letI : IsAffine (H ⊗ H).left := AffineKernelCharacterDefectDescent.product_affine H H
  letI : IsAffine (E ⊗ (E ⊗ E)).left := AffineKernelCharacterDefectDescent.product_affine E (E ⊗ E)
  letI : IsAffine (H ⊗ (H ⊗ H)).left := AffineKernelCharacterDefectDescent.product_affine H (H ⊗ H)
  obtain ⟨hF,hS⟩ := tensor_cover f f hf hs hf hs
  obtain ⟨hF',hS'⟩ := tensor_cover f (f ⊗ₘ f) hf hs hF hS
  exact cover_coordinates (f ⊗ₘ (f ⊗ₘ f)) hF' hS'

variable [GrpObj E] [GrpObj H] [IsMonHom f] [IsCommMonObj E]
include hf hs in
/-- The TOP cover reflects commutativity of same H. -/
theorem target_commutative : IsCommMonObj H := by
  have hc : (fst H H)*(snd H H) = (snd H H)*(fst H H) := by
    apply hom_ext (f ⊗ₘ f) (pair_coordinates f hf hs)
    rw [MonObj.comp_mul,MonObj.comp_mul,tensorHom_fst,tensorHom_snd,
      ← MonObj.mul_comp,← MonObj.mul_comp,mul_comm (fst E E) (snd E E)]
  apply (isCommMonObj_iff_isMulCommutative H).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  have he := congrArg (fun a => lift p q ≫ a) hc
  simpa only [MonObj.comp_mul,lift_fst,lift_snd] using he
end LocalDensityMass.AffineFaithfulFlatReflection
