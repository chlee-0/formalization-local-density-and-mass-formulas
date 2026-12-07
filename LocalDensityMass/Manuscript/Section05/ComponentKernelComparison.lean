import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityFiniteLangSmoothnessAndCentre
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.QuotientPowerImageBridge

/-! The component sequence and surjectivity over finite extensions follow from
the quotient isomorphism obtained by factoring the power map. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

universe u

namespace LocalDensityMass.BasedLattice

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

attribute [local instance] finiteLangGGroup

local instance powerImageHGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D

local instance powerImagePhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) :=
  L.identityResidualMapToIdentity_isMonHom D m hm

private theorem powerImageFactor_isIso :
    IsIso (L.identityRightInvariantResidualIdentityFactor D m hm) := by
  rw [← L.quotientResidualIdentityIso_hom D m hm]
  infer_instance

/-- The component group-scheme sequence is exact as in (5b). -/
theorem componentSequence_fppf_exact :
    Mono (L.reducedKernelComponentsToAmbient D m hm) ∧
      IsIso (L.componentKernelComparison D m hm) ∧
      Flat (L.ambientComponentsToResidual D m hm).left ∧
      Surjective (L.ambientComponentsToResidual D m hm).left ∧
      LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left := by
  letI := L.powerImageFactor_isIso D m hm
  have hη := L.reducedKernelIdentityIntersection_pi_identity_of_quotientMono D m hm
    (inferInstance : Mono (L.identityRightInvariantResidualIdentityFactor D m hm))
  have hleft := L.reducedKernelComponentsToAmbient_mono_of_intersection_projection D m hm hη
  have hphi : Surjective (L.identityResidualMapToIdentity D m hm).left := by
    letI := (L.identityRightInvariantProjection_flat_surjective D m hm).2
    rw [← L.identityRightInvariantResidualIdentityFactor_source D m hm, Over.comp_left]
    infer_instance
  exact L.componentSequence_fppf_exact_of_maps D m hm
    (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)) hleft hphi

/-- The restricted residual map is surjective on every finite extension, as in (5c). -/
theorem component_quotientfinite_extension_surjective
    (E : Type u) [Field E] [Algebra κ E] [FiniteDimensional κ E] :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E)) :=
  L.component_quotientfinite_extension_surjective_of_quotientIso D m hm E (L.powerImageFactor_isIso D m hm)

/-- The component sequence is fppf exact and the restriction of φ
to the identity components is surjective on points over every finite field extension. -/
theorem component_kernel_comparison :
    (Mono (L.reducedKernelComponentsToAmbient D m hm) ∧
      IsIso (L.componentKernelComparison D m hm) ∧
      Flat (L.ambientComponentsToResidual D m hm).left ∧
      Surjective (L.ambientComponentsToResidual D m hm).left ∧
      LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left) ∧
    (∀ (E : Type u) [Field E] [Algebra κ E] [FiniteDimensional κ E],
      Function.Surjective (GroupSchemeKernel.pointHom
        (L.identityResidualMapToIdentity D m hm) (AffineEtaleReduction.affine (A := κ) E))) :=
  ⟨L.componentSequence_fppf_exact D m hm,
    fun E _ _ _ => L.component_quotientfinite_extension_surjective D m hm E⟩

end LocalDensityMass.BasedLattice
