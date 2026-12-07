import LocalDensityMass.Foundations.LatticeTheory.SquareReductionLinearNormalForm
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingOverlap

noncomputable section
namespace LocalDensityMass.FrobeniusEnvelopingLinearNormalForm
open MvPolynomial SquareReductionLinearNormalForm FrobeniusEnvelopingBasis
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)

theorem relations_eq :
    relations (fun i => b.repr (F (b i))) = polynomialRelations F b := by
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  exact FrobeniusEnvelopingOverlap.relation_eq F b i

theorem normal_kernel (p : MvPolynomial I k) :
    linearNormal (fun i => b.repr (F (b i))) p = 0 ↔ p ∈ polynomialRelations F b := by
  simpa only [relations_eq] using linearNormal_eq_zero_iff (fun i => b.repr (F (b i))) p

def polynomialLinearEquiv :
    (SquarefreeExponent I →₀ k) ≃ₗ[k] (MvPolynomial I k ⧸ polynomialRelations F b) :=
  (quotientLinearEquiv (fun i => b.repr (F (b i)))).trans
    (Ideal.quotientEquivAlgOfEq k (relations_eq F b)).toLinearEquiv

theorem polynomialLinearEquiv_single (d : SquarefreeExponent I) (c : k) :
    polynomialLinearEquiv F b (Finsupp.single d c) =
      Ideal.Quotient.mk (polynomialRelations F b) (monomial d.val c) := by
  change Ideal.quotientEquivAlgOfEq k (relations_eq F b)
    (quotientLinearEquiv (fun i => b.repr (F (b i))) (Finsupp.single d c)) = _
  rw [quotientLinearEquiv_single]
  exact Ideal.quotientEquivAlgOfEq_mk k (relations_eq F b) (monomial d.val c)

/-- A squarefree coefficient representation of the same whole restricted enveloping algebra. No finite-dimensional or PBW premise. -/
def coordinateLinearEquiv :
    (SquarefreeExponent I →₀ k) ≃ₗ[k] FrobeniusEnvelopingAlgebra.Coordinate k M F :=
  (polynomialLinearEquiv F b).trans (polynomialEquiv F hF b).symm.toLinearEquiv

include hF in
theorem coordinateLinearEquiv_single (d : SquarefreeExponent I) (c : k) :
    coordinateLinearEquiv F hF b (Finsupp.single d c) =
      (polynomialEquiv F hF b).symm
        (Ideal.Quotient.mk (polynomialRelations F b) (monomial d.val c)) := by
  change (polynomialEquiv F hF b).symm (polynomialLinearEquiv F b (Finsupp.single d c)) = _
  rw [polynomialLinearEquiv_single]

end LocalDensityMass.FrobeniusEnvelopingLinearNormalForm
