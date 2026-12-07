import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineFirstImageKernel
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryImageFFTransport

/-! first-image quotient constructs its whole unit fibre,
explicit kernel iso and scalar TOP data for every character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable (hG : SchemeLinear.IsUnipotent G)

local instance firstImageKernelGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance firstImageKernelAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance firstImageKernelFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance firstImageKernelComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ centralElementaryObject G) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageKernelGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

include j in
theorem centralClosedSubgroup_isCommMonObj : IsCommMonObj N := by
  letI : Mono j := Over.mono_of_mono_left j
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro a b
  apply (cancel_mono j).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]

include hG

/-- first-image quotient,whole kernel,closed composite
and kernel group iso. No supplied kernel,scalar,FF or iso certificate. -/
theorem centralClosedSubgroup_exists_first_image_whole_kernel (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : AffineEtaleReduction.comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r =
        1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
      ∃ hq : IsMonHom q,
      letI := hq
      letI ownAlgebra : Algebra B (NaiveOrthogonal.globalRing N) := AffineFirstImageKernel.scalarAlgebra B q
      letI ownModule : Module B (NaiveOrthogonal.globalRing N) := @Algebra.toModule B (NaiveOrthogonal.globalRing N) _ _ ownAlgebra
      letI ownTower := AffineFirstImageKernel.scalarTower B q
      letI := AffineFirstImageKernel.originalKernelGroup B q
      letI := AffineFirstImageKernel.nativeKernelGroup B q
      IsClosedImmersion (GroupSchemeKernel.inclusion q ≫ j).left ∧
      Module.FaithfullyFlat B (NaiveOrthogonal.globalRing N) ∧
      AffineExtensionCoordinates.coefficientMap B q = B.val ∧
      (@AffineGaExtensionDescent.projection κ _ B (NaiveOrthogonal.globalRing N) _ _ _ _ ownAlgebra ownTower) =
        PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r ∧
      IsPullback (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso N).hom) (toUnit _)
        ((@AffineGaExtensionDescent.projection κ _ B (NaiveOrthogonal.globalRing N) _ _ _ _ ownAlgebra ownTower))
        η[AffineEtaleReduction.affine (A := κ) B] ∧
      IsMonHom (AffineFirstImageKernel.kernelIso B q).hom ∧ IsMonHom (AffineFirstImageKernel.kernelIso B q).inv := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  obtain ⟨r,hr,hδ,hq,hc,hF,hS,hff⟩ :=
    centralClosedSubgroup_exists_first_image_faithfullyFlat G hG j hN
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  letI : IsMonHom q := hq
  letI ownAlgebra : Algebra B (NaiveOrthogonal.globalRing N) := AffineFirstImageKernel.scalarAlgebra B q
  letI ownModule : Module B (NaiveOrthogonal.globalRing N) := @Algebra.toModule B (NaiveOrthogonal.globalRing N) _ _ ownAlgebra
  letI ownTower := AffineFirstImageKernel.scalarTower B q
  letI := AffineFirstImageKernel.originalKernelGroup B q
  letI := AffineFirstImageKernel.nativeKernelGroup B q
  letI := GroupSchemeKernel.inclusion_closed q
  refine ⟨hq,?_,AffineFirstImageKernel.module_faithfullyFlat B q hff,hc,?_,
    AffineFirstImageKernel.kernel_isPullback B q,(AffineFirstImageKernel.kernelIso_groups B q).1,
    (AffineFirstImageKernel.kernelIso_groups B q).2⟩
  · change IsClosedImmersion (_ ≫ _)
    infer_instance
  · exact (AffineExtensionCoordinates.projection_eq B q).trans (by
      simp only [q,← Category.assoc,Iso.inv_hom_id,Category.id_comp])

/-- Same constructed whole kernel and every character now construct normalized coordinate/cocycle, with all TOP FF/kernel/scalar inputs derived. -/
theorem centralClosedSubgroup_exists_first_image_kernel_cocycle (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : AffineEtaleReduction.comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r =
        1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
      ∃ hq : IsMonHom q,
      letI := hq
      letI := AffineFirstImageKernel.originalKernelGroup B q
      letI ownAlgebra : Algebra B (NaiveOrthogonal.globalRing N) := AffineFirstImageKernel.scalarAlgebra B q
      letI ownModule : Module B (NaiveOrthogonal.globalRing N) := @Algebra.toModule B (NaiveOrthogonal.globalRing N) _ _ ownAlgebra
      letI ownTower := AffineFirstImageKernel.scalarTower B q
      ∀ (φ : GroupSchemeKernel.object q ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ],
      IsCommMonObj (AffineEtaleReduction.affine (A := κ) B) ∧
        ∃ t : AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N) ⟶ AdditiveGroupScheme.object κ,
          η[AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)] ≫ t = η[AdditiveGroupScheme.object κ] ∧
          (GroupSchemeKernel.inclusion q ≫ (ComponentAffine.globalIso N).hom) ≫ t = φ ∧
          ∃ c : AffineEtaleReduction.affine (A := κ) B ⊗ AffineEtaleReduction.affine (A := κ) B ⟶ AdditiveGroupScheme.object κ,
            ((@AffineGaExtensionDescent.projection κ _ B (NaiveOrthogonal.globalRing N) _ _ _ _ ownAlgebra ownTower) ⊗ₘ
              (@AffineGaExtensionDescent.projection κ _ B (NaiveOrthogonal.globalRing N) _ _ _ _ ownAlgebra ownTower)) ≫ c =
              KernelCharacterMultiplicationDefect.map t ∧ SchemeAdditiveCocycle.Normalized c := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  letI : IsCommMonObj N := centralClosedSubgroup_isCommMonObj G j
  obtain ⟨r,hr,hδ,hq,hc,hF,hS,hff⟩ :=
    centralClosedSubgroup_exists_first_image_faithfullyFlat G hG j hN
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  let q := (ComponentAffine.globalIso N).hom ≫ PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  letI : IsMonHom q := hq
  refine ⟨hq,?_⟩
  intro φ hφ
  exact AffineFirstImageKernel.exists_normalized B q hff φ
end LocalDensityMass.AffineCenter
