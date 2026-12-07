import LocalDensityMass.Geometry.Residual.ResidualProductFactors
import LocalDensityMass.SourceDensityResidualProduct

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Actual density in the closed factor form,with physical N and native U beta.
The separate weighted invariant/recursion comparisons are not assumed or supplied. -/
theorem hasLocalDensity_closedFactors_of_quadraticOrders_smoothness_and_centre
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    HasLocalDensity D L
      ((2:ℝ)^((L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups:ℤ)+
          (L.evenResidualCount D:ℤ)-1)*
        (Nat.card κ:ℝ)^(L.physicalLatticeExponent D)*
        (∏ i ∈ L.evenResidualIndices D,
          (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
            (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
        ∏ i ∈ L.oddResidualIndices D,(pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ)) := by
  have hd := L.hasLocalDensity_residualProduct_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  rw [L.residualProduct_closed_factors_of_quadraticOrders D quadraticOrders] at hd
  let b : ℤ := L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  let c : ℕ := L.evenResidualCount D
  have h2 : (2:ℝ)^(b-1)*(2:ℝ)^(c:ℤ) = (2:ℝ)^(b+(c:ℤ)-1) := by
    rw [←zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
    ring
  have hv : (2:ℝ)^(b-1)*(Nat.card κ:ℝ)^(L.physicalLatticeExponent D)*
      ((2:ℝ)^c*
        (∏ i ∈ L.evenResidualIndices D,
          (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
            (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
        ∏ i ∈ L.oddResidualIndices D,(pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ)) =
      (2:ℝ)^(b+(c:ℤ)-1)*(Nat.card κ:ℝ)^(L.physicalLatticeExponent D)*
        (∏ i ∈ L.evenResidualIndices D,
          (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
            (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
        ∏ i ∈ L.oddResidualIndices D,(pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ) := by
    rw [←h2,zpow_natCast]
    ring
  change HasLocalDensity D L _ at hd
  rw [hv] at hd
  exact hd

/-- The closed-factor density with the smoothness and centre criteria and the component exponent. -/
theorem hasLocalDensity_closedFactors_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    HasLocalDensity D L
      ((2:ℝ)^((L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups:ℤ)+
          (L.evenResidualCount D:ℤ)-1)*
        (Nat.card κ:ℝ)^(L.physicalLatticeExponent D)*
        (∏ i ∈ L.evenResidualIndices D,
          (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
            (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
        ∏ i ∈ L.oddResidualIndices D,(pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ)) := by
  exact L.hasLocalDensity_closedFactors_of_quadraticOrders_smoothness_and_centre D m hm
    (LocalDensityMass.finiteQuadraticOrders_criterion κ) Smoothness ReductiveGroups

end LocalDensityMass.BasedLattice
