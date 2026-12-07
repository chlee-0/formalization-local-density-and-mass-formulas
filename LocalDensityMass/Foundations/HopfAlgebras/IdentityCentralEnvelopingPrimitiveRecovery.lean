import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingPrimitiveRecovery
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingPrimitiveRecovery
import LocalDensityMass.Lattice.IdentityCentralEnvelopingBasis

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance envelopingEnvelopingPrimitiveRecoveryAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance envelopingEnvelopingPrimitiveRecoveryAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance envelopingEnvelopingPrimitiveRecoveryAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance recoveryHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance recoveryAlgebra : Algebra κ (L.identityCentralElementaryGamma D m hm) :=
  (L.identityCentralElementaryHopf D m hm).toHopfAlgebraStruct.toBialgebra.toAlgebra

/-- Every primitive of same U(P(E)) is ONE UNIQUE primitive generator. The whole coproduct,including tensor infinitesimals,
is used. No primitive-recovery,FG,evaluation-injectivity or classification premise. -/
theorem identityCentralEnveloping_primitive_recovery
    (x : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (L.identityCentralElementaryGamma D m hm))
    (hx : FrobeniusEnvelopingGroup.delta κ (L.identityCentralPrimitives D m hm)
      (L.identityCentralPrimitiveFrobenius D m hm) x = 1 ⊗ₜ[κ] x + x ⊗ₜ[κ] 1) :
    ∃! r : L.identityCentralPrimitives D m hm,
      FrobeniusEnvelopingAlgebra.generator κ _
        (L.identityCentralPrimitiveFrobenius D m hm) r = x := by
  exact AffineCenter.centralEnveloping_primitive_recovery (L.reducedKernelIdentityObject D m hm) x hx

end LocalDensityMass.BasedLattice
