import LocalDensityMass.Foundations.LatticeTheory.SquareReductionLinearNormalForm

noncomputable section
open scoped BigOperators
namespace LocalDensityMass.SquarefreeExponentWords
open MvPolynomial SquareReductionLinearNormalForm
universe u
variable {I : Type u}
local instance : DecidableEq I := Classical.decEq I

def exponent (s : Finset I) : I →₀ ℕ := s.sum (fun i => Finsupp.single i 1)

theorem exponent_apply (s : Finset I) (i : I) : exponent s i = if i ∈ s then 1 else 0 := by
  classical
  simp [exponent,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']

def toExponent (s : Finset I) : SquarefreeExponent I :=
  ⟨exponent s,by intro i; rw [exponent_apply]; split_ifs <;> omega⟩

theorem support_exponent (s : Finset I) : (exponent s).support = s := by
  classical
  ext i
  simp [Finsupp.mem_support_iff,exponent_apply]

theorem exponent_support (d : SquarefreeExponent I) : exponent d.val.support = d.val := by
  classical
  ext i
  rw [exponent_apply]
  by_cases hi : d.val i = 0
  · simp [hi]
  · have hd := d.property i
    have hone : d.val i = 1 := by omega
    simp [Finsupp.mem_support_iff,hi,hone]

def equiv : Finset I ≃ SquarefreeExponent I where
  toFun := toExponent
  invFun d := d.val.support
  left_inv := support_exponent
  right_inv d := Subtype.ext (exponent_support d)

theorem product_X {k : Type u} [CommRing k] (s : Finset I) :
    (∏ i ∈ s, X i : MvPolynomial I k) = monomial (exponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exponent]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,ih]
    simp only [exponent,Finset.sum_insert hi,X,monomial_mul_monomial,mul_one]

end LocalDensityMass.SquarefreeExponentWords
