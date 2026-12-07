import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingBasis
import LocalDensityMass.Foundations.GroupSchemes.SquareReductionOverlap

noncomputable section
namespace LocalDensityMass.FrobeniusEnvelopingOverlap
open MvPolynomial FrobeniusEnvelopingBasis
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (b : Module.Basis I k M)

theorem linearImage_degree (i : I) : (linearImage F b i).totalDegree ≤ 1 := by
  rw [linearImage_coefficients]
  exact SquareReductionOverlap.linearForm_degree _

/-- The generic relation is literally the generator of the whole ideal. -/
theorem relation_eq (i : I) :
    SquareReductionOverlap.relation (fun s => b.repr (F (b s))) i =
      linearImage F b i - X i ^ 2 := by
  rw [SquareReductionOverlap.relation, linearImage_coefficients]
  rfl

/-- Every basis-relation ambiguity has a lower-degree resolution inside
the same polynomial ring, retaining every coefficient of F on both basis vectors. -/
theorem overlap_strict (e : I →₀ ℕ) (c : k) (hc : c ≠ 0) (i j : I) :
    let q := monomial e c
    let r := fun s => linearImage F b s - X s ^ 2
    (q * X j ^ 2 * r i - q * X i ^ 2 * r j =
      q * linearImage F b j * r i - q * linearImage F b i * r j) ∧
    (q * linearImage F b j * r i).totalDegree < (q * X i ^ 2 * X j ^ 2).totalDegree ∧
    (q * linearImage F b i * r j).totalDegree < (q * X i ^ 2 * X j ^ 2).totalDegree := by
  simpa only [relation_eq, linearImage_coefficients, SquareReductionOverlap.linearForm] using
    SquareReductionOverlap.overlap_strict (fun s => b.repr (F (b s))) e c hc i j

end LocalDensityMass.FrobeniusEnvelopingOverlap
