import LocalDensityMass.Foundations.Smoothness.TangentSmoothness
import LocalDensityMass.LocalDensity.Dyadic.DensityClosedFactors
import LocalDensityMass.SourceNativeTopIndependenceRestricted
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveCentreCharTwo

/-! The original closed-factor density with the exact native component count. -/

noncomputable section
open scoped BigOperators

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable [complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A]

include complete

open Classical in
/-- The manuscript's local-density formula with the indicator-sum component
count and the signed exponent for the factor of two. -/
theorem sourceDensity_hasLocalDensity_manuscriptClose :
    HasLocalDensity D L
      ((2 : ℝ) ^ ((((L.oddResidualIndices D).card -
          ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
            D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 : ℕ) : ℤ) +
          (L.evenResidualCount D : ℤ) - 1) *
        (Nat.card κ : ℝ) ^ (L.physicalLatticeExponent D) *
        (∏ i ∈ L.evenResidualIndices D,
          (1 - (L.densityResidualSplitSign D i : ℝ) *
            (Nat.card κ : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
          (pFactor (Nat.card κ) (L.residualDimension D i / 2 - 1) : ℝ)) *
        ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card κ) (L.residualDimension D i / 2) : ℝ)) := by
  classical
  let m := L.geometricDilatationStage_identityDefect D 0
  have hm : L.geometricDilatationStage_identityDefect D 0 ≤ m := le_rfl
  let Smoothness := LocalDensityMass.Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)
  let ReductiveGroups := LocalDensityMass.Foundations.ReductiveGroups.centreCriterion_charTwo κ
  have hβ := L.sourceUNativeComponentBeta_eq_indicator_sum_viaRestrictedTorsor
    D m hm Smoothness ReductiveGroups
  have hd := L.hasLocalDensity_closedFactors_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  rw [hβ] at hd
  exact hd

end LocalDensityMass.BasedLattice
