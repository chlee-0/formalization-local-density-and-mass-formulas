import LocalDensityMass.Geometry.Residual.ResidualProductPoints
import LocalDensityMass.LocalDensity.Dyadic.DensityFromResidualPointCount

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Literal normalized FULL residual factors in original eq:density-reduction.
The two general classical criteria remain explicit and unproved. -/
theorem hasLocalDensity_residualProduct_of_smoothness_and_centre
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    HasLocalDensity D L
      ((2 : ℝ) ^ ((L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups : ℤ)-1) *
        (Nat.card κ : ℝ) ^ L.physicalLatticeExponent D *
        ∏ j : ↑(L.residualIndices D),
          (Nat.card κ : ℝ) ^ (-((L.residualDimension D j.val *
            (L.residualDimension D j.val-1) / 2 : ℕ) : ℤ)) *
          (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
            L.residualProductFamily D j) : ℝ)) := by
  let q : ℝ := Nat.card κ
  let N : ℤ := L.physicalLatticeExponent D
  let dim : ↑(L.residualIndices D) → ℕ := fun j =>
    L.residualDimension D j.val * (L.residualDimension D j.val-1) / 2
  let h : ℕ := ∑ j, dim j
  let c : ↑(L.residualIndices D) → ℝ := fun j =>
    Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductFamily D j)
  have hq : q ≠ 0 := by
    change (Nat.card κ : ℝ) ≠ 0
    exact_mod_cast (Nat.card_pos (α := κ)).ne'
  have hc : (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      L.residualProductTarget D) : ℝ) = ∏ j, c j := by
    have he := congrArg (fun z : ℕ => (z : ℝ)) (L.card_residualProductPoints D)
    simpa only [c,Nat.cast_prod] using he
  have hp : (∏ j, q^(-(dim j : ℤ))) = q^(-(h : ℤ)) := by
    simp_rw [zpow_neg,zpow_natCast]
    rw [Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
  have hv : q^(N-(h : ℤ))*(Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      L.residualProductTarget D) : ℝ) = q^N*∏ j, q^(-(dim j : ℤ))*c j := by
    rw [hc,Finset.prod_mul_distrib,hp]
    rw [←mul_assoc,←zpow_add₀ hq]
    congr 2
  have hd := L.hasLocalDensity_of_reductiveCount D m hm Smoothness ReductiveGroups
  change HasLocalDensity D L
    ((2 : ℝ)^((L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups : ℤ)-1)*
      q^(N-(h : ℤ))*(Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        L.residualProductTarget D) : ℝ)) at hd
  rw [mul_assoc,hv,←mul_assoc] at hd
  exact hd
end LocalDensityMass.BasedLattice
