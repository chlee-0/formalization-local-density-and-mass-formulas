import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingWordCoordinates
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The whole word basis detects the linear generators,
including for arbitrary semilinear quotients and infinite primitive spaces. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.FrobeniusEnvelopingGeneratorInjection
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingSpanning
  FrobeniusEnvelopingWordCoordinates
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)

include hF in
/-- Every singleton coefficient is the basis coordinate. -/
theorem coefficient_generator (i : I) (m : M) :
    coefficient F hF b {i} (generator k M F m) = b.repr m i := by
  classical
  have h : (coefficient F hF b {i}).comp (generator k M F) = b.coord i := by
    apply b.ext
    intro j
    have hw : generator k M F (b j) = basisWord F b {j} := by simp [basisWord]
    simp only [LinearMap.comp_apply,hw,coefficient_word]
    by_cases hij : j = i
    · subst j
      simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij,hji]
  exact LinearMap.congr_fun h m

include hF in
/-- Arbitrary field basis and PBW coordinates give injection.
There is no finite-dimensional,primitive-module or supplied PBW premise. -/
theorem generator_injective : Function.Injective (generator k M F) := by
  let b := Module.Free.chooseBasis k M
  intro x y hxy
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  exact (coefficient_generator F hF b i x).symm.trans
    ((congrArg (coefficient F hF b {i}) hxy).trans (coefficient_generator F hF b i y))

end LocalDensityMass.FrobeniusEnvelopingGeneratorInjection
