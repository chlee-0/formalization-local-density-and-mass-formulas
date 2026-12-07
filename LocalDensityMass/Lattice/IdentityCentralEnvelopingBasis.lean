import LocalDensityMass.Lattice.AffineCenterElementaryEnvelopingBasis
import LocalDensityMass.Lattice.PrimitiveEnvelopingBasis
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralEnvelopingEvaluation

noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance envelopingEnvelopingBasisAmbientGroup : CategoryTheory.GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance envelopingEnvelopingBasisAmbientAffine : AlgebraicGeometry.IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec _))
local instance envelopingEnvelopingBasisAmbientFinite : AlgebraicGeometry.LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance basisHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance basisGammaAlgebra : Algebra κ (L.identityCentralElementaryGamma D m hm) :=
  (L.identityCentralElementaryHopf D m hm).toHopfAlgebraStruct.toBialgebra.toAlgebra

/-- Possibly infinite basis, whole polynomial quotient, both inverse maps,
every primitive and entire polynomial evaluation. No PBW/FG certificate. -/
theorem identityCentralEnveloping_basis_presentation :
    ∃ I : Type u, ∃ b : Module.Basis I κ (L.identityCentralPrimitives D m hm),
    ∃ e : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (L.identityCentralElementaryGamma D m hm) ≃ₐ[κ]
      MvPolynomial I κ ⧸ FrobeniusEnvelopingBasis.polynomialRelations
        (L.identityCentralPrimitiveFrobenius D m hm) b,
    (∀ r : L.identityCentralPrimitives D m hm, e (FrobeniusEnvelopingAlgebra.generator κ _
        (L.identityCentralPrimitiveFrobenius D m hm) r) =
      Ideal.Quotient.mk _ (b.constr κ MvPolynomial.X r)) ∧
    (∀ i : I, e.symm (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      FrobeniusEnvelopingAlgebra.generator κ _
        (L.identityCentralPrimitiveFrobenius D m hm) (b i)) ∧
    (∀ p : MvPolynomial I κ, L.identityCentralEnvelopingEvaluation D m hm
        (e.symm (Ideal.Quotient.mk _ p)) =
      (MvPolynomial.aeval (fun i => (b i : L.identityCentralElementaryGamma D m hm)) :
        MvPolynomial I κ →ₐ[κ] L.identityCentralElementaryGamma D m hm) p) := by
  exact AffineCenter.centralEnveloping_basis_presentation (L.reducedKernelIdentityObject D m hm)

theorem identityCentralEnveloping_generator_injective :
    Function.Injective (FrobeniusEnvelopingAlgebra.generator κ
      (L.identityCentralPrimitives D m hm)
      (L.identityCentralPrimitiveFrobenius D m hm)) := by
  exact AffineCenter.centralEnveloping_generator_injective (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
