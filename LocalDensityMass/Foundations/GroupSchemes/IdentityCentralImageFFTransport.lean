import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryImageFFTransport
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerReduction
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! Image-coefficient tensor faithful flatness in the finite-image branch of
same closed N. Gamma(N) kernel transport is kept explicit. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance imagesImageFFTransportAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance imagesImageFFTransportAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance imagesImageFFTransportAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance elementaryImagesImageFFTransportSource_originalGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance elementaryImagesImageFFTransportSource_originalAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance elementaryImagesImageFFTransportSource_originalFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom j] [IsClosedImmersion j.left]
local instance elementaryImagesImageFFTransportSource_originalGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- Primitive and finite/Ga cases. In the finite branch the
coefficient tensor map is faithfully flat, without any injection,
flatness,kernel or nilpotence certificate. N and SpecGamma(N) whole
kernels are not silently identified by this statement. -/
theorem identityCentralClosedSubgroup_exists_image_tensor_faithfullyFlat (hN : (𝟙 N) ≠ 1) :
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
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_image_tensor_faithfullyFlat κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN

/-- Primitive and the same N->first possibly nonreduced B
projection are group/Flat/Surjective with canonical Gamma FF. No N smoothness
or reducedness and no supplied image/kernel/FF certificate. -/
theorem identityCentralClosedSubgroup_exists_first_image_faithfullyFlat (hN : (𝟙 N) ≠ 1) :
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
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_first_image_faithfullyFlat κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN
end LocalDensityMass.BasedLattice
