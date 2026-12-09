import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineCenterElementaryFirstImageKernel
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerReduction
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! first-image quotient constructs its whole unit fibre,
explicit kernel iso and scalar TOP data for every character. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance imagesFirstImageKernelAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance imagesFirstImageKernelAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance imagesFirstImageKernelAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance firstImageKernelGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance firstImageKernelAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance firstImageKernelFT : LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance firstImageKernelComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (j : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom j] [IsClosedImmersion j.left]
local instance firstImageKernelGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

include j in
theorem identityCentralClosedSubgroup_isCommMonObj : IsCommMonObj N := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_isCommMonObj κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc

/-- first-image quotient,whole kernel,closed composite
and kernel group iso. No supplied kernel,scalar,FF or iso certificate. -/
theorem identityCentralClosedSubgroup_exists_first_image_whole_kernel (hN : (𝟙 N) ≠ 1) :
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
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_first_image_whole_kernel κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN

/-- Same whole kernel and every character now construct normalized coordinate/cocycle, with all TOP FF/kernel/scalar inputs derived. -/
theorem identityCentralClosedSubgroup_exists_first_image_kernel_cocycle (hN : (𝟙 N) ≠ 1) :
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
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_exists_first_image_kernel_cocycle κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    (L.reducedKernelIdentity_unipotent D m hm) N _ j hj hc hN
end LocalDensityMass.BasedLattice
