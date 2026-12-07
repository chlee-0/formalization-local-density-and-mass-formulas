import LocalDensityMass.Invariants.SquarefreeExponentWords
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingLinearNormalForm
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingSpanning

noncomputable section
open scoped BigOperators TensorProduct
namespace LocalDensityMass.FrobeniusEnvelopingWordCoordinates
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingBasis FrobeniusEnvelopingSpanning
  FrobeniusEnvelopingLinearNormalForm
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)
local instance : DecidableEq I := Classical.decEq I

def wordEquiv : (Finset I →₀ k) ≃ₗ[k] Coordinate k M F :=
  (Finsupp.domLCongr SquarefreeExponentWords.equiv).trans (coordinateLinearEquiv F hF b)

include hF in
theorem wordEquiv_single_one (s : Finset I) :
    wordEquiv F hF b (Finsupp.single s 1) = basisWord F b s := by
  change coordinateLinearEquiv F hF b
    (Finsupp.domLCongr SquarefreeExponentWords.equiv (Finsupp.single s 1)) = _
  rw [Finsupp.domLCongr_single,coordinateLinearEquiv_single]
  change (polynomialEquiv F hF b).symm
    (Ideal.Quotient.mk _ (MvPolynomial.monomial (SquarefreeExponentWords.exponent s) 1)) = _
  rw [← SquarefreeExponentWords.product_X]
  simp only [map_prod,basisWord,polynomialEquiv_symm_variable]

include hF in
theorem wordEquiv_single (s : Finset I) (c : k) :
    wordEquiv F hF b (Finsupp.single s c) = c • basisWord F b s := by
  have hc : Finsupp.single s c = c • (Finsupp.single s 1 : Finset I →₀ k) := by simp
  rw [hc,map_smul,wordEquiv_single_one]

def wordBasis : Module.Basis (Finset I) k (Coordinate k M F) :=
  Module.Basis.ofRepr (wordEquiv F hF b).symm

include hF in
theorem wordBasis_apply (s : Finset I) : wordBasis F hF b s = basisWord F b s :=
  wordEquiv_single_one F hF b s

def coefficient (s : Finset I) : Coordinate k M F →ₗ[k] k :=
  (Finsupp.lapply s).comp (wordEquiv F hF b).symm.toLinearMap

include hF in
theorem coefficient_word (s t : Finset I) :
    coefficient F hF b s (basisWord F b t) = if t = s then 1 else 0 := by
  classical
  rw [← wordEquiv_single_one F hF b t]
  change ((wordEquiv F hF b).symm (wordEquiv F hF b (Finsupp.single t 1))) s = _
  rw [LinearEquiv.symm_apply_apply,Finsupp.single_apply]

include hF in
theorem coefficient_one (s : Finset I) :
    coefficient F hF b s 1 = if s = ∅ then 1 else 0 := by
  simpa only [basisWord,Finset.prod_empty,eq_comm] using coefficient_word F hF b s ∅

def tensorCoefficient (s t : Finset I) :
    Coordinate k M F ⊗[k] Coordinate k M F →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (coefficient F hF b s) (coefficient F hF b t))

include hF in
theorem tensorCoefficient_tmul (s t : Finset I) (x y : Coordinate k M F) :
    tensorCoefficient F hF b s t (x ⊗ₜ[k] y) =
      coefficient F hF b s x * coefficient F hF b t y := by
  simp only [tensorCoefficient,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,smul_eq_mul]

end LocalDensityMass.FrobeniusEnvelopingWordCoordinates
