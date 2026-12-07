import LocalDensityMass.Lattice.PrimitiveEnvelopingBasis
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingEvaluation

noncomputable section
namespace LocalDensityMass.AffineCenter
universe u
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

local instance basisHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance basisGammaAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra

/-- Possibly infinite basis, whole polynomial quotient, both inverse maps,
every primitive and entire polynomial evaluation. No PBW/FG certificate. -/
theorem centralEnveloping_basis_presentation :
    ∃ I : Type u, ∃ b : Module.Basis I κ (centralPrimitives G),
    ∃ e : PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (centralElementaryGamma G) ≃ₐ[κ]
      MvPolynomial I κ ⧸ FrobeniusEnvelopingBasis.polynomialRelations
        (centralPrimitiveFrobenius G) b,
    (∀ r : centralPrimitives G, e (FrobeniusEnvelopingAlgebra.generator κ _
        (centralPrimitiveFrobenius G) r) =
      Ideal.Quotient.mk _ (b.constr κ MvPolynomial.X r)) ∧
    (∀ i : I, e.symm (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      FrobeniusEnvelopingAlgebra.generator κ _
        (centralPrimitiveFrobenius G) (b i)) ∧
    (∀ p : MvPolynomial I κ, centralEnvelopingEvaluation G
        (e.symm (Ideal.Quotient.mk _ p)) =
      (MvPolynomial.aeval (fun i => (b i : centralElementaryGamma G)) :
        MvPolynomial I κ →ₐ[κ] centralElementaryGamma G) p) := by
  let b := Module.Free.chooseBasis κ (centralPrimitives G)
  refine ⟨_,b,FrobeniusEnvelopingBasis.polynomialEquiv
    (centralPrimitiveFrobenius G)
    (PrimitiveFrobeniusCoordinates.frobenius_smul κ _) b,?_,?_,?_⟩
  · exact FrobeniusEnvelopingBasis.polynomialEquiv_generator _ _ b
  · exact FrobeniusEnvelopingBasis.polynomialEquiv_symm_variable _ _ b
  · exact PrimitiveEnvelopingBasis.polynomial_evaluation κ _ b

theorem centralEnveloping_generator_injective :
    Function.Injective (FrobeniusEnvelopingAlgebra.generator κ
      (centralPrimitives G)
      (centralPrimitiveFrobenius G)) :=
  PrimitiveEnvelopingBasis.generator_injective κ _

end LocalDensityMass.AffineCenter
