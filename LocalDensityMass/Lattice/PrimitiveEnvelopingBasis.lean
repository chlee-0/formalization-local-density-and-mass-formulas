import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingBasis
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation

noncomputable section
namespace LocalDensityMass.PrimitiveEnvelopingBasis
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingBasis PrimitiveFrobeniusCoordinates
universe u
variable (k R : Type u) [Field k] [CharP k 2] [CommRing R] [HopfAlgebra k R]

/-- For the primitive module, evaluation already reflects its generators.
This does not assert injectivity of evaluation on the whole enveloping algebra. -/
theorem generator_injective : Function.Injective (generator k (Carrier k R) (frobenius k R)) := by
  intro x y h
  apply Subtype.ext
  have he := congrArg (PrimitiveEnvelopingEvaluation.evaluation k R) h
  simpa only [PrimitiveEnvelopingEvaluation.evaluation_generator] using he

variable {I : Type u} (b : Module.Basis I k (Carrier k R))

/-- Entire polynomial evaluation on the same primitive coordinates. -/
theorem polynomial_evaluation (p : MvPolynomial I k) :
    PrimitiveEnvelopingEvaluation.evaluation k R
      ((polynomialEquiv (frobenius k R) (frobenius_smul k R) b).symm
        (Ideal.Quotient.mk (polynomialRelations (frobenius k R) b) p)) =
      MvPolynomial.aeval (fun i => (b i : R)) p := by
  have h : (PrimitiveEnvelopingEvaluation.evaluation k R).comp
      ((polynomialEquiv (frobenius k R) (frobenius_smul k R) b).symm.toAlgHom.comp
        (Ideal.Quotient.mkₐ k (polynomialRelations (frobenius k R) b))) =
      MvPolynomial.aeval (fun i => (b i : R)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change PrimitiveEnvelopingEvaluation.evaluation k R
      ((polynomialEquiv (frobenius k R) (frobenius_smul k R) b).symm
        (Ideal.Quotient.mk (polynomialRelations (frobenius k R) b) (MvPolynomial.X i))) = _
    rw [polynomialEquiv_symm_variable,PrimitiveEnvelopingEvaluation.evaluation_generator]
    simp only [MvPolynomial.aeval_X]
  exact DFunLike.congr_fun h p

end LocalDensityMass.PrimitiveEnvelopingBasis
