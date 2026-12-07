import LocalDensityMass.LocalDensity.Dyadic.DensityResidualGroupPoints
import LocalDensityMass.Foundations.OrthogonalGroups.FiniteQuadraticOrders

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Taylor's characteristic-two odd order on same regular residual Q. -/
theorem residualOrthogonalOrder_odd_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hodd : L.residualDimension D i % 2 = 1) :
    (Nat.card (L.residualOrthogonalGroup D i) : ℤ) =
      (Nat.card κ : ℤ)^((L.residualDimension D i/2)^2) *
        ∏ j ∈ Finset.range (L.residualDimension D i/2),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : Module.finrank κ (L.Residual D i) = 2*(L.residualDimension D i/2)+1 := by
    change L.residualDimension D i = 2*(L.residualDimension D i/2)+1
    omega
  simpa only [pow_two] using (quadraticOrders (L.Residual D i) (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i)).1 _ hd

/-- Positive even residuals use intrinsic splitness,with no caller regularity certificate. -/
theorem residualOrthogonalOrder_even_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hi : i ∈ L.residualIndices D) (heven : L.residualDimension D i % 2 = 0) :
    letI := L.residualModule D i
    (Nat.card (L.residualOrthogonalGroup D i) : ℤ) =
      2*(Nat.card κ : ℤ)^((L.residualDimension D i/2)*(L.residualDimension D i/2-1))*
        ((Nat.card κ : ℤ)^(L.residualDimension D i/2)-
          ClassicalCriteria.FiniteQuadraticOrders.sign (L.residualQuadratic D i))*
        ∏ j ∈ Finset.range (L.residualDimension D i/2-1),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hp := (L.mem_residualIndices_iff_dimension_pos D i).mp hi
  have hr : 0 < L.residualDimension D i/2 := by omega
  have hd : Module.finrank κ (L.Residual D i) = 2*(L.residualDimension D i/2) := by
    change L.residualDimension D i = 2*(L.residualDimension D i/2)
    omega
  exact (quadraticOrders (L.Residual D i) (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i)).2 _ hr hd

/-- Raw order of full H_i(kappa),including the odd dimension-one case. -/
theorem residualPointsOrder_odd_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hodd : L.residualDimension D i % 2 = 1) :
    (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      Over.mk (L.residualReducedQuadraticProjection D i)) : ℤ) =
      (Nat.card κ : ℤ)^((L.residualDimension D i/2)^2) *
        ∏ j ∈ Finset.range (L.residualDimension D i/2),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  rw [L.density_residualOrthogonalPoints_card D i]
  exact L.residualOrthogonalOrder_odd_of_quadraticOrders D quadraticOrders i hodd

/-- Raw positive even full H_i order. The component factor2 occurs exactly once. -/
theorem residualPointsOrder_even_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hi : i ∈ L.residualIndices D) (heven : L.residualDimension D i % 2 = 0) :
    letI := L.residualModule D i
    (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      Over.mk (L.residualReducedQuadraticProjection D i)) : ℤ) =
      2*(Nat.card κ : ℤ)^((L.residualDimension D i/2)*(L.residualDimension D i/2-1))*
        ((Nat.card κ : ℤ)^(L.residualDimension D i/2)-
          ClassicalCriteria.FiniteQuadraticOrders.sign (L.residualQuadratic D i))*
        ∏ j ∈ Finset.range (L.residualDimension D i/2-1),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  letI := L.residualModule D i
  rw [L.density_residualOrthogonalPoints_card D i]
  exact L.residualOrthogonalOrder_even_of_quadraticOrders D quadraticOrders i hi heven
end LocalDensityMass.BasedLattice
