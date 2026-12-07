import LocalDensityMass.Foundations.OrthogonalGroups.FiniteOddOrthogonalComparison
import LocalDensityMass.Geometry.Residual.SymplecticOrder
import LocalDensityMass.Foundations.OrthogonalGroups.SplitOrthogonalOrder
import LocalDensityMass.Foundations.OrthogonalGroups.NonsplitOrthogonalOrder

/-! The universal finite quadratic order criterion. -/
noncomputable section
open Module
open scoped BigOperators
universe u
namespace LocalDensityMass

/-- Every finite characteristic-two field satisfies the exact existing the characteristic-two isometry order criterion for all same-universe finite modules and regular Q.
No basis, comparison, quotient, count, order or the characteristic-two isometry order criterion is input. -/
theorem finiteQuadraticOrders_criterion (k : Type u)
    [Field k] [Fintype k] [CharP k 2] :
    ClassicalCriteria.FiniteQuadraticOrders.Criterion k := by
  classical
  intro V _ _ _ Q hQ
  constructor
  · intro r hdim
    have ho : Odd (finrank k V) := ⟨r,by omega⟩
    obtain ⟨v,hQv,hv,hN,hCd,E,hE⟩ :=
      Quadratic.finite_odd_orthogonal_polarQuotient_equiv Q hQ ho
    have hdC : finrank k (V ⧸ Quadratic.radicalLine (K := k) v) = 2*r := by omega
    have hc := (Nat.card_congr E.toEquiv).trans (Quadratic.symplectic_card
      (Quadratic.quotientPolar Q v hv) (Quadratic.quotientPolar_isAlt Q v hv) hN r hdC)
    have hp (j : ℕ) : 1 ≤ Nat.card k ^ (2*(j+1)) := by
      have hpos : 0 < Nat.card k ^ (2*(j+1)) := pow_pos Nat.card_pos _
      omega
    have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_sub (hp _),
      Nat.cast_one] using hcZ
  · intro r hr hdim
    by_cases hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q
    · exact isSplit_orthogonal_card Q hQ r hr hdim hs
    · exact not_isSplit_orthogonal_card Q hQ r hr hdim hs

end LocalDensityMass
