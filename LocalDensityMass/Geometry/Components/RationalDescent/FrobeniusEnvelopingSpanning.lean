import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingBasis
import LocalDensityMass.Foundations.GroupSchemes.SquarefreeSpanning

noncomputable section
open scoped BigOperators
namespace LocalDensityMass.FrobeniusEnvelopingSpanning
open FrobeniusEnvelopingAlgebra FrobeniusEnvelopingBasis SquarefreeSpanning
universe u
variable {k M I : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
  (F : M →+ M) (hF : ∀ c : k, ∀ m : M, F (c • m) = c^2 • F m)
  (b : Module.Basis I k M)

theorem quotient_square_mem (i : I) :
    (Ideal.Quotient.mkₐ k (polynomialRelations F b) (MvPolynomial.X i))^2 ∈
      Submodule.span k (Set.range fun j =>
        Ideal.Quotient.mkₐ k (polynomialRelations F b) (MvPolynomial.X j)) := by
  rw [variable_square F b i]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

theorem quotient_span :
    carrier (k := k) (fun i => Ideal.Quotient.mkₐ k (polynomialRelations F b)
      (MvPolynomial.X i)) = ⊤ :=
  span_eq_top (Ideal.Quotient.mkₐ k (polynomialRelations F b))
    (quotient_square_mem F b) (Ideal.Quotient.mk_surjective)

def basisWord (s : Finset I) : Coordinate k M F := ∏ i ∈ s, generator k M F (b i)

theorem inverse_word (s : Finset I) :
    (polynomialEquiv F hF b).symm (word (fun i =>
      Ideal.Quotient.mkₐ k (polynomialRelations F b) (MvPolynomial.X i)) s) = basisWord F b s := by
  simp only [word,basisWord,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact polynomialEquiv_symm_variable F hF b i

include hF in
/-- Spanning of the whole enveloping algebra; independence is not asserted. -/
theorem span_basisWord : Submodule.span k (Set.range (basisWord F b)) = ⊤ := by
  apply top_unique
  intro z _
  have hz : polynomialEquiv F hF b z ∈
      carrier (k := k) (fun i => Ideal.Quotient.mkₐ k (polynomialRelations F b)
        (MvPolynomial.X i)) := by rw [quotient_span]; trivial
  have h : ∀ y ∈ carrier (k := k) (fun i => Ideal.Quotient.mkₐ k (polynomialRelations F b)
        (MvPolynomial.X i)),
      (polynomialEquiv F hF b).symm y ∈ Submodule.span k (Set.range (basisWord F b)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,rfl⟩ := hy
      rw [inverse_word]
      exact Submodule.subset_span ⟨s,rfl⟩
    | zero => simpa only [map_zero] using (Submodule.span k (Set.range (basisWord F b))).zero_mem
    | add a c _ _ ha hc => simpa only [map_add] using Submodule.add_mem _ ha hc
    | smul c a _ ha => simpa only [map_smul] using Submodule.smul_mem _ c ha
  simpa only [AlgEquiv.symm_apply_apply] using h _ hz

include hF in
theorem linearCombination_surjective :
    Function.Surjective (Finsupp.linearCombination k (basisWord F b)) := by
  rw [← LinearMap.range_eq_top,Finsupp.range_linearCombination]
  exact span_basisWord F hF b

end LocalDensityMass.FrobeniusEnvelopingSpanning
