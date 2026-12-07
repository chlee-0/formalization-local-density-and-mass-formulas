import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCokernelDualNumbers
import LocalDensityMass.Foundations.HopfAlgebras.FiniteCoalgebraDualNumbers
import LocalDensityMass.Foundations.HopfAlgebras.IdentityCentralCokernelSkewPrimitive

/-! For every finite subcoalgebra embedded in same Q, its
convolution dual has no surjective algebra map to dual numbers.
The theorem does not assume such a quotient or a coetale certificate. -/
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
local instance cokernelCokernelDualNumbersAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance cokernelCokernelDualNumbersAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance cokernelCokernelDualNumbersAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

/-- Same Q rules out every dual-number quotient of every finite coalgebra dual. -/
theorem identityCentralEnvelopingCokernel_no_dual_number_quotient :
    letI target : GrpObj (AffineEtaleReduction.affine (A := κ)
        (L.identityCentralEnvelopingCokernelAlgebra D m hm)) :=
      L.identityCentralEnvelopingCokernelGroup D m hm
    letI native : HopfAlgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      AffineHopf.hopf (k := κ) _
    letI : Module κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toAlgebra.toModule
    letI : Coalgebra κ (L.identityCentralEnvelopingCokernelAlgebra D m hm) :=
      native.toHopfAlgebraStruct.toBialgebra.toCoalgebra
    ∀ (C : Type u) [AddCommGroup C] [Module κ C] [Coalgebra κ C] [Module.Finite κ C]
      (j : C →ₗc[κ] L.identityCentralEnvelopingCokernelAlgebra D m hm),
      Function.Injective j →
      ∀ f : FiniteCoalgebraDualNumbers.DualAlgebra (k := κ) C →ₐ[κ] TrivSqZeroExt κ κ,
        ¬ Function.Surjective f := by
  exact AffineCenter.centralEnvelopingCokernel_no_dual_number_quotient (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
