import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelSkewPrimitive
import LocalDensityMass.Foundations.HopfAlgebras.AffineSkewPrimitiveNormalization
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralEnvelopingCokernel

/-! Exact group-like division obstruction in12.18 for the Q.
The primitive-zero input is derived from the existing theorem. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cokernelCokernelSkewPrimitiveAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance cokernelCokernelSkewPrimitiveAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance cokernelCokernelSkewPrimitiveAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

/-- Every normalized skew primitive in same affine group Q is zero.
No primitive-free,FT,quotient,multiplicative-type or triviality certificate. -/
theorem identityCentralEnvelopingCokernel_skew_primitives_zero :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    ∀ a b : L.identityCentralEnvelopingCokernelAlgebra D m hm,
      AffineEtaleReduction.comultiplication (A := κ) _ a = a ⊗ₜ[κ] a →
      AffineEtaleReduction.counit (A := κ) _ a = 1 →
      AffineEtaleReduction.comultiplication (A := κ) _ b = a ⊗ₜ[κ] b + b ⊗ₜ[κ] a →
      b = 0 := by
  exact AffineCenter.centralEnvelopingCokernel_skew_primitives_zero (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
