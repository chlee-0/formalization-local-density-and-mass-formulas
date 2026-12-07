import Mathlib.FieldTheory.ChevalleyWarning
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

open scoped BigOperators
open MvPolynomial

namespace TauCeti

variable {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]

private theorem presentedForm_rank_le_two_of_anisotropic (p : RegularFormPresentation K)
    (hp : (presentedForm p).Anisotropic) : p.1 ≤ 2 := by
  classical
  by_contra h
  let f : MvPolynomial (Fin p.1) K := ∑ i, C (p.2 i : K) * X i ^ 2
  have hdeg : f.totalDegree ≤ 2 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have heval (x : Fin p.1 → K) : eval x f = presentedForm p x := by
    simp only [f, MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_pow, MvPolynomial.eval_X, presentedForm_apply, pow_two]
  letI fieldCharacteristic : CharP K (ringChar K) := ringChar.charP K
  have hdvd := char_dvd_card_solutions (ringChar K) (f := f)
    (hdeg.trans_lt (by simpa only [Fintype.card_fin] using Nat.lt_of_not_ge h))
  letI zeroLocusUnique : Unique {x : Fin p.1 → K // eval x f = 0} :=
    { default := ⟨0, by rw [heval, map_zero]⟩
      uniq x := Subtype.ext (hp x.val ((heval x.val).symm.trans x.property)) }
  rw [Fintype.card_unique, Nat.dvd_one] at hdvd
  exact CharP.ringChar_ne_one hdvd

/-- An anisotropic regular quadratic space over a finite field has rank at most two. -/
theorem RegularFormClass.Anisotropic.rank_le_two {c : RegularFormClass K}
    (h : c.Anisotropic) : c.rank ≤ 2 := by
  induction c using Quotient.inductionOn with
  | h p =>
    rw [RegularFormClass.rank_mk]
    exact presentedForm_rank_le_two_of_anisotropic p ((RegularFormClass.anisotropic_mk p).mp h)

end TauCeti
