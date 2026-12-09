import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelStructure
import LocalDensityMass.Geometry.Components.ComponentSchemes.IdentityComponentConjugation
import LocalDensityMass.Geometry.Components.KernelComparison.KernelIdentityComponent

/-! Ambient conjugation normality of same residue field U⁰.
The reverse intersection equality and reductive quotient are not asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance normalityUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance normalityAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance normalityAmbientAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance normalityAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance normalityAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance normalityAmbientIdentityAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance normalityAmbientIdentityGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance normalityAmbientIdentityHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance normalityOwnGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance normalityRestrictedHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance normalityOwnConnected : ConnectedSpace (L.reducedKernelIdentityObject D m hm).left := L.reducedKernelIdentity_connected D m hm
local instance normalityOwnInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) := L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance normalityUHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) := L.residualReducedKernelSourceInclusion_isMonHom D m hm



local instance normalityUClosed : IsClosedImmersion (L.residualReducedKernelSourceInclusion D m hm).left :=
  L.residualReducedKernelSourceInclusion_closed D m hm
local instance normalityUMono : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
local instance normalityUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance normalityUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance normalityGAffine : IsAffine (L.componentResidueObject D m).left :=
  (L.componentResidue_geometry D m).1
local instance normalityGFinite : LocallyOfFiniteType (L.componentResidueObject D m).hom :=
  (L.componentResidue_geometry D m).2

/-- Same U normality constructs the whole restricted source-U⁰
conjugation into U, with all projections and group operations. -/
theorem reducedKernelIdentity_conjugation_into_u :
    ∃ c : L.componentResidueObject D m ⊗ L.reducedKernelIdentityObject D m hm ⟶
        L.residualReducedKernelObject D m hm,
      c ≫ L.residualReducedKernelSourceInclusion D m hm =
        fst _ _ * (snd _ _ ≫ L.reducedKernelIdentityInclusion D m hm ≫
          L.residualReducedKernelSourceInclusion D m hm) * (fst _ _)⁻¹ := by
  let G := L.componentResidueObject D m
  let U0 := L.reducedKernelIdentityObject D m hm
  let T := G ⊗ U0
  let u : T ⟶ G := snd G U0 ≫ L.reducedKernelIdentityInclusion D m hm ≫
    L.residualReducedKernelSourceInclusion D m hm
  have hu : u ∈ (L.residualReducedKernelSourcePointHom D m hm T).range :=
    ⟨snd G U0 ≫ L.reducedKernelIdentityInclusion D m hm,rfl⟩
  obtain ⟨c,hc⟩ := (L.residualReducedKernelSourcePointHom_range_normal D m hm T).conj_mem
    u hu (fst G U0)
  exact ⟨c,hc⟩

/-- True geometric slices/whole finite-etale detection construct U⁰'s
ambient conjugation morphism. No normality/factor certificate received. -/
theorem reducedKernelIdentity_conjugation_factor :
    ∃ c0 : L.componentResidueObject D m ⊗ L.reducedKernelIdentityObject D m hm ⟶
        L.reducedKernelIdentityObject D m hm,
      c0 ≫ L.reducedKernelIdentityInclusion D m hm ≫
        L.residualReducedKernelSourceInclusion D m hm =
        fst _ _ * (snd _ _ ≫ L.reducedKernelIdentityInclusion D m hm ≫
          L.residualReducedKernelSourceInclusion D m hm) * (fst _ _)⁻¹ := by
  obtain ⟨c,hc⟩ := L.reducedKernelIdentity_conjugation_into_u D m hm
  obtain ⟨c0,h0,_⟩ := ComponentGalois.identityConjugation_existsUnique
    (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)
    (L.residualReducedKernelSourceInclusion D m hm) c hc
  change c0 ≫ L.reducedKernelIdentityInclusion D m hm = c at h0
  let c0' : L.componentResidueObject D m ⊗ L.reducedKernelIdentityObject D m hm ⟶
      L.reducedKernelIdentityObject D m hm := c0
  have h0' : c0' ≫ L.reducedKernelIdentityInclusion D m hm = c := h0
  exact ⟨c0', (Category.assoc c0' (L.reducedKernelIdentityInclusion D m hm)
    (L.residualReducedKernelSourceInclusion D m hm)).symm.trans
      ((congrArg (fun z => z ≫ L.residualReducedKernelSourceInclusion D m hm) h0').trans hc)⟩

/-- The inclusion of U⁰ is a group morphism. -/
def reducedKernelIdentitySourceInclusion : L.reducedKernelIdentityObject D m hm ⟶ L.componentResidueObject D m :=
  L.reducedKernelIdentityInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm
local instance normalitySourceInclusionHom : IsMonHom (L.reducedKernelIdentitySourceInclusion D m hm) :=
  CategoryTheory.instIsMonHomComp _ _

/-- Entire group laws and closedness of the U⁰ inclusion. -/
theorem reducedKernelIdentitySourceInclusion_isMonHom :
    IsMonHom (L.reducedKernelIdentitySourceInclusion D m hm) :=
  CategoryTheory.instIsMonHomComp _ _

theorem reducedKernelIdentitySourceInclusion_closed :
    IsClosedImmersion (L.reducedKernelIdentitySourceInclusion D m hm).left := by
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- The restriction to retained Gtilde⁰ is also a CLOSED group inclusion. -/
theorem reducedKernelIdentityToIdentity_closed :
    IsClosedImmersion (L.reducedKernelIdentityToIdentity D m hm).left := by
  letI := L.identityKernelInclusion_closed D m
  letI := L.reducedKernelIdentitySourceInclusion_closed D m hm
  have he : (L.reducedKernelIdentityToIdentity D m hm).left ≫
      (L.identityKernelInclusion D m).left =
      (L.reducedKernelIdentitySourceInclusion D m hm).left :=
    congrArg (fun f => f.left) (L.reducedKernelIdentityToIdentity_triangle D m hm)
  haveI : IsClosedImmersion ((L.reducedKernelIdentityToIdentity D m hm).left ≫
      (L.identityKernelInclusion D m).left) := by rw [he]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.reducedKernelIdentityToIdentity D m hm).left (L.identityKernelInclusion D m).left

/-- Normality in the full ambient group holds on every scheme test. -/
theorem reducedKernelIdentitySource_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom (L.reducedKernelIdentitySourceInclusion D m hm) X).range.Normal := by
  obtain ⟨c,hc⟩ := L.reducedKernelIdentity_conjugation_factor D m hm
  exact GroupConjugation.pointImage_normal (L.reducedKernelIdentitySourceInclusion D m hm) c hc X

/-- Ambient normality restricts to the same retained Gtilde⁰, preserving the
whole triangle. -/
theorem reducedKernelIdentity_conjugation_identity_factor :
    ∃ c0 : L.identityKernelObject D m ⊗ L.reducedKernelIdentityObject D m hm ⟶
        L.reducedKernelIdentityObject D m hm,
      c0 ≫ L.reducedKernelIdentityToIdentity D m hm =
        fst _ _ * (snd _ _ ≫ L.reducedKernelIdentityToIdentity D m hm) * (fst _ _)⁻¹ := by
  obtain ⟨c,hc⟩ := L.reducedKernelIdentity_conjugation_factor D m hm
  let G0 := L.identityKernelObject D m
  let U0 := L.reducedKernelIdentityObject D m hm
  let v : G0 ⊗ U0 ⟶ L.componentResidueObject D m ⊗ U0 :=
    lift (fst G0 U0 ≫ L.identityKernelInclusion D m) (snd G0 U0)
  letI := L.identityKernelInclusion_closed D m
  letI : Mono (L.identityKernelInclusion D m) := Over.mono_of_mono_left _
  refine ⟨v ≫ c,?_⟩
  apply (cancel_mono (L.identityKernelInclusion D m)).mp
  rw [Category.assoc,Category.assoc,L.reducedKernelIdentityToIdentity_triangle,
    ← Category.assoc,Category.assoc,hc]
  have hf : v ≫ fst (L.componentResidueObject D m) U0 =
      fst G0 U0 ≫ L.identityKernelInclusion D m := lift_fst _ _
  have hs : v ≫ snd (L.componentResidueObject D m) U0 = snd G0 U0 := lift_snd _ _
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,hf,
    ← Category.assoc,hs,← L.reducedKernelIdentityToIdentity_triangle,
    MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,Category.assoc]

/-- U⁰ is normal in retained Gtilde⁰ on all residue field scheme tests. -/
theorem reducedKernelIdentityToIdentity_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom (L.reducedKernelIdentityToIdentity D m hm) X).range.Normal := by
  letI := L.reducedKernelIdentityToIdentity_isMonHom D m hm
  obtain ⟨c,hc⟩ := L.reducedKernelIdentity_conjugation_identity_factor D m hm
  exact GroupConjugation.pointImage_normal (L.reducedKernelIdentityToIdentity D m hm) c hc X
end LocalDensityMass.BasedLattice
