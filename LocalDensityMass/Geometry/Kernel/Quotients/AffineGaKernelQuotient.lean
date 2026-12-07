import LocalDensityMass.Foundations.FlatDescent.AffineGroupQuotientDescent
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelFactorPullback
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Foundations.Unipotence.LeadingLayerAdditiveEmbedding

/-! The supplied Ga character descends through its whole-kernel cover.
The pullback cover reflects the entire descended kernel, including
nilpotents. No reducedness or finite-type premise is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGaKernelQuotient
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {N E H : Over (NaiveOrthogonal.Base (A := k))}
  [GrpObj N] [GrpObj E] [GrpObj H] [IsAffine E.left] [IsAffine H.left]
local instance gaGroup : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance gaAffine : IsAffine (AdditiveGroupScheme.object k).left := inferInstanceAs (IsAffine (Spec _))
variable (q : E ⟶ H) [IsMonHom q] (n : N ⟶ E) [IsMonHom n]
  (hkq : IsPullback n (toUnit _) q η[H])
  (χ : E ⟶ AdditiveGroupScheme.object k) [IsMonHom χ]
  (hkχ : IsPullback n (toUnit _) χ η[AdditiveGroupScheme.object k])
  (hf : Flat q.left) (hs : Surjective q.left)

include hkq hkχ hf hs in
/-- The descended whole kernel is trivial, and the factor is mono. -/
theorem factor_kernel_mono (χbar : H ⟶ AdditiveGroupScheme.object k) [IsMonHom χbar]
    (he : q ≫ χbar = χ) :
    letI := GroupSchemeKernel.groupObject χbar
    (𝟙 (GroupSchemeKernel.object χbar) = 1) ∧ Mono χbar := by
  letI := GroupSchemeKernel.groupObject χ
  letI := GroupSchemeKernel.groupObject χbar
  letI := GroupSchemeKernel.inclusion_isMonHom χ
  letI := GroupSchemeKernel.inclusion_isMonHom χbar
  letI := GroupSchemeKernel.inclusion_mono χbar
  letI := GroupSchemeKernel.inclusion_closed χ
  letI := GroupSchemeKernel.inclusion_closed χbar
  letI : IsAffine (GroupSchemeKernel.object χ).left :=
    isAffine_of_isAffineHom (GroupSchemeKernel.inclusion χ).left
  letI : IsAffine (GroupSchemeKernel.object χbar).left :=
    isAffine_of_isAffineHom (GroupSchemeKernel.inclusion χbar).left
  let s := GroupKernelFactor.comparison q χbar χ he
  letI : IsMonHom s := GroupKernelFactor.comparison_isMonHom q χbar χ he
  have hpb := GroupKernelFactor.scheme_isPullback q χbar χ he
  have hsf : Flat s.left := MorphismProperty.of_isPullback (P := @Flat) hpb hf
  have hss : Surjective s.left := MorphismProperty.of_isPullback (P := @Surjective) hpb hs
  let z := hkχ.lift (GroupSchemeKernel.inclusion χ) (toUnit _) (by
    rw [GroupSchemeKernel.inclusion_identity,Hom.one_def])
  have hz : z ≫ n = GroupSchemeKernel.inclusion χ := hkχ.lift_fst _ _ _
  have hkill : GroupSchemeKernel.inclusion χ ≫ q = 1 := by
    rw [← hz,Category.assoc,KernelCharacterDifference.kernel_identity q n hkq,MonObj.comp_one]
  have hsz : s = 1 := by
    apply (cancel_mono (GroupSchemeKernel.inclusion χbar)).mp
    rw [GroupKernelFactor.comparison_triangle,hkill,MonObj.one_comp]
  have hid : 𝟙 (GroupSchemeKernel.object χbar) = 1 := by
    apply AffineFaithfulFlatReflection.hom_ext s
      (AffineFaithfulFlatReflection.cover_coordinates s hsf hss)
    rw [Category.comp_id,MonObj.comp_one,hsz]
  have hunit : pullback.snd χbar η[AdditiveGroupScheme.object k] =
      toUnit (GroupSchemeKernel.object χbar) := Subsingleton.elim _ _
  have hkernel := IsPullback.of_hasPullback χbar η[AdditiveGroupScheme.object k]
  rw [hunit] at hkernel
  exact ⟨hid,WholeKernelMonomorphism.mono_of_trivial_pullback
    (GroupSchemeKernel.inclusion χbar) χbar hkernel hid⟩

include hkq hkχ hf hs in
/-- The supplied character has a unique genuine GROUP factor, which is mono. -/
theorem exists_unique_mono_factor :
    ∃! χbar : H ⟶ AdditiveGroupScheme.object k,
      IsMonHom χbar ∧ q ≫ χbar = χ ∧ Mono χbar := by
  have hff := AffineFaithfulFlatReflection.cover_coordinates q hf hs
  have hkill := KernelCharacterDifference.kernel_identity χ n hkχ
  obtain ⟨χbar,⟨hgroup,he⟩,hu⟩ :=
    AffineGroupQuotientDescent.exists_unique_group_factor q hff χ n hkq hkill
  letI := hgroup
  have hm := (factor_kernel_mono q n hkq χ hkχ hf hs χbar he).2
  exact ⟨χbar,⟨hgroup,he,hm⟩,fun a ha => hu a ⟨ha.1,ha.2.1⟩⟩
end LocalDensityMass.AffineGaKernelQuotient
