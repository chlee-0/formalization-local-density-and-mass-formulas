import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageFFTransport
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryPrimitiveImage

/-! Image-coefficient tensor faithful flatness in the finite-image branch of
same constructed closed N. Gamma(N) kernel transport is kept explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable (hG : SchemeLinear.IsUnipotent G)

local instance elementaryImagesImageFFTransportGeneric_originalGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance elementaryImagesImageFFTransportGeneric_originalAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance elementaryImagesImageFFTransportGeneric_originalFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ centralElementaryObject G) [IsMonHom j] [IsClosedImmersion j.left]
local instance elementaryImagesImageFFTransportGeneric_originalGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

include hG

/-- Primitive and finite/Ga cases. In the finite branch the
coefficient tensor map is faithfully flat, without any injection,
flatness,kernel or nilpotence certificate. N and SpecGamma(N) whole
kernels are not silently identified by this statement. -/
theorem centralClosedSubgroup_exists_image_tensor_faithfullyFlat (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : AffineEtaleReduction.comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r =
        1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      (∃ hf : Module.Finite κ B,
        letI := hf
        let t := FinitePrimitivePowerImage.exponent (k := κ) B
        let H := PrimitiveImageAlgebra.powerImage (k := κ) (NaiveOrthogonal.globalRing N) r t
        letI : Algebra H (NaiveOrthogonal.globalRing N) := (B.val.comp H.val).toAlgebra
        (AffineMixedKernelMaps.coefficientMap (algebraDR := (B.val.comp H.val).toAlgebra)
          (towerDBR := PrimitiveImageAlgebra.powerIntermediateTower (k := κ)
            (NaiveOrthogonal.globalRing N) r t) H B (NaiveOrthogonal.globalRing N)).toRingHom.FaithfullyFlat) ∨
      ∃ e : AffineEtaleReduction.affine (A := κ) B ≅ AdditiveGroupScheme.object κ,
        e.hom = PrimitiveImageAlgebra.inclusion (k := κ) (NaiveOrthogonal.globalRing N) r ∧
        IsMonHom e.hom ∧ IsMonHom e.inv := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : LocallyOfFiniteType N.hom := by rw [← j.w]; infer_instance
  letI : Algebra.FiniteType κ (NaiveOrthogonal.globalRing N) := ComponentAffine.globalFiniteType N
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
  obtain ⟨r, hr, hp⟩ := centralClosedSubgroupGamma_exists_nonzero_primitive G hG j hN
  have hδ := (AffineHopf.primitive_iff (NaiveOrthogonal.globalRing N) r).mp hp
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  classical
  by_cases ha : IsAlgebraic κ r
  · let hf : Module.Finite κ B := PrimitiveImageAlgebra.finite_of_integral (k := κ) _ r ha.isIntegral
    letI := hf
    refine Or.inl ⟨hf,?_⟩
    exact PrimitiveImageAlgebra.reducedPowerImageTensor_faithfullyFlat (k := κ)
      (NaiveOrthogonal.globalRing N) r hδ
  · exact Or.inr ⟨PrimitiveImageAlgebra.gaIso (k := κ) _ r hδ ha,rfl,
      PrimitiveImageAlgebra.gaIso_group (k := κ) _ r hδ ha⟩

/-- Primitive and the same constructed N->first possibly nonreduced B
projection are group/Flat/Surjective with canonical Gamma FF. No N smoothness
or reducedness and no supplied image/kernel/FF certificate. -/
theorem centralClosedSubgroup_exists_first_image_faithfullyFlat (hN : (𝟙 N) ≠ 1) :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    ∃ r : NaiveOrthogonal.globalRing N, r ≠ 0 ∧
      ∃ hr : AffineEtaleReduction.comultiplication (A := κ) (NaiveOrthogonal.globalRing N) r =
        1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1,
      let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
      letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hr
      let q := (ComponentAffine.globalIso N).hom ≫
        PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
      IsMonHom q ∧
      AffineEtaleReduction.coordinates B ((ComponentAffine.globalIso N).inv ≫ q) = B.val ∧
      Flat q.left ∧ Surjective q.left ∧
      (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  letI : LocallyOfFiniteType N.hom := by rw [← j.w]; infer_instance
  letI : Algebra.FiniteType κ (NaiveOrthogonal.globalRing N) := ComponentAffine.globalFiniteType N
  letI : LocallyOfFiniteType (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
    AffineFieldFlat.coordinateGroup N
  letI := AffineHopf.hopf (k := κ) (NaiveOrthogonal.globalRing N)
  obtain ⟨r, hr, hp⟩ := centralClosedSubgroupGamma_exists_nonzero_primitive G hG j hN
  have hδ := (AffineHopf.primitive_iff (NaiveOrthogonal.globalRing N) r).mp hp
  refine ⟨r,hr,hδ,?_⟩
  let B := PrimitiveImageAlgebra.algebra (k := κ) (NaiveOrthogonal.globalRing N) r
  letI := PrimitiveImageAlgebra.group (k := κ) (NaiveOrthogonal.globalRing N) r hδ
  letI : IsMonHom (ComponentAffine.globalIso N).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r) :=
    PrimitiveImageAlgebra.projection_isMonHom (k := κ) _ r hδ
  have hgeom : Flat (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r).left ∧
      Surjective (PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r).left := by
    classical
    by_cases ha : IsAlgebraic κ r
    · letI : Module.Finite κ B := PrimitiveImageAlgebra.finite_of_integral (k := κ) _ r ha.isIntegral
      exact PrimitiveImageAlgebra.finiteImage_projection_flat_surjective (k := κ) _ r hδ
    · exact PrimitiveImageAlgebra.projection_flat_surjective_of_transcendental (k := κ) _ r hδ ha
  letI := hgeom.1
  letI := hgeom.2
  let q := (ComponentAffine.globalIso N).hom ≫
    PrimitiveImageAlgebra.projection (k := κ) (NaiveOrthogonal.globalRing N) r
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) B).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have hF : Flat q.left := by change Flat (_ ≫ _); infer_instance
  have hS : Surjective q.left := by change Surjective (_ ≫ _); infer_instance
  refine ⟨inferInstance,?_,hF,hS,
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hF,hS⟩⟩
  simp only [q,← Category.assoc,Iso.inv_hom_id,Category.id_comp,
    PrimitiveImageAlgebra.projection,AffineEtaleReduction.coordinates_affineMap]
end LocalDensityMass.AffineCenter
