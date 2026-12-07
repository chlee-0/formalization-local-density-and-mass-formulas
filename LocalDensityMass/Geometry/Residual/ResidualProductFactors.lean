import LocalDensityMass.LocalDensity.Dyadic.DensityResidualNormalized
import LocalDensityMass.Geometry.Residual.ResidualProductBasic
import LocalDensityMass.Geometry.Residual.FiniteQuadraticOrdersCriterion

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Split same finite support and extract one2 per positive even factor. -/
theorem residualProduct_closed_factors_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) :
    (∏ j : ↑(L.residualIndices D),
      (Nat.card κ : ℝ)^(-((L.residualDimension D j.val*(L.residualDimension D j.val-1)/2:ℕ):ℤ))*
      (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductFamily D j):ℝ)) =
    (2:ℝ)^(L.evenResidualCount D)*
      (∏ i ∈ L.evenResidualIndices D,
        (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
        (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
      ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ) := by
  classical
  let f : ℕ → ℝ := fun i =>
    (Nat.card κ:ℝ)^(-((L.residualDimension D i*(L.residualDimension D i-1)/2:ℕ):ℤ))*
      (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        Over.mk (L.residualReducedQuadraticProjection D i)):ℝ)
  let e : ℕ → ℝ := fun i =>
    (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
      (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ)
  let o : ℕ → ℝ := fun i => (pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ)
  have he : (∏ i ∈ L.evenResidualIndices D, f i) =
      (2:ℝ)^(L.evenResidualCount D)*∏ i ∈ L.evenResidualIndices D,e i := by
    calc
      _ = ∏ i ∈ L.evenResidualIndices D,2*e i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hh := (L.mem_evenResidualIndices D i).mp hi
        have hp : i ∈ L.residualIndices D := (L.mem_residualIndices_iff_dimension_pos D i).mpr hh.1
        have hm : L.residualDimension D i % 2 = 0 := by
          obtain ⟨r,hr⟩ := hh.2
          omega
        simpa only [f,e,mul_assoc] using L.residualPoints_normalized_even_of_quadraticOrders D quadraticOrders i hp hm
      _ = _ := by rw [Finset.prod_mul_distrib];simp only [Finset.prod_const,evenResidualCount]
  have ho : (∏ i ∈ L.oddResidualIndices D,f i) = ∏ i ∈ L.oddResidualIndices D,o i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact L.residualPoints_normalized_odd_of_quadraticOrders D quadraticOrders i
      (Nat.odd_iff.mp ((L.mem_oddResidualIndices D i).mp hi).2)
  have hp : (∏ i ∈ L.residualIndices D,f i) =
      (∏ i ∈ L.evenResidualIndices D,f i)*(∏ i ∈ L.oddResidualIndices D,f i) := by
    simpa only [evenResidualIndices,oddResidualIndices,Nat.not_even_iff_odd] using
      (Finset.prod_filter_mul_prod_filter_not (L.residualIndices D)
        (fun i => Even (L.residualDimension D i)) f).symm
  change (∏ j : ↑(L.residualIndices D),f j.val) =
    (2:ℝ)^(L.evenResidualCount D)*(∏ i ∈ L.evenResidualIndices D,e i)*∏ i ∈ L.oddResidualIndices D,o i
  rw [Finset.prod_coe_sort,hp,he,ho]

/-- The residual product with proved finite orthogonal orders. -/
theorem density_residualProduct_closed_factors :
    (∏ j : ↑(L.residualIndices D),
      (Nat.card κ : ℝ)^(-((L.residualDimension D j.val*(L.residualDimension D j.val-1)/2:ℕ):ℤ))*
      (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductFamily D j):ℝ)) =
    (2:ℝ)^(L.evenResidualCount D)*
      (∏ i ∈ L.evenResidualIndices D,
        (1-(L.densityResidualSplitSign D i:ℝ)*(Nat.card κ:ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
        (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ))*
      ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card κ) (L.residualDimension D i/2):ℝ) := by
  exact L.residualProduct_closed_factors_of_quadraticOrders D (LocalDensityMass.finiteQuadraticOrders_criterion κ)

end LocalDensityMass.BasedLattice
