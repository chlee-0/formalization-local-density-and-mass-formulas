import LocalDensityMass.Invariants.ComponentRelationsScheme
import LocalDensityMass.Manuscript.Section08.LocalDensityInvariants

/-! Use the path-top product calculation in the measure proof of
`thm:local-density-invariants`. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section08

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local instance instS08DensityMeasurable : MeasurableSpace X := choIntegralBorel L D
local notation "terminal" => L.geometricDilatationStage_identityDefect D 0
local notation "tangentCriterion" =>
  Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)

open Classical in
/-- The density formula once the Gram limit and canonical comparison are
supplied on the very same relative measure. -/
theorem density_hasLocalDensity_closed_formula_of_measureComparison
    (μrel : Measure X)
    (h55 : HasLocalDensity D L ((1 / 2 : ℝ) * (μrel univ).toReal))
    (h56 : CanonicalMeasureComparison L D terminal le_rfl μrel) :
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
        ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card κ) (L.residualDimension D i / 2) : ℝ)) :=
  density_hasLocalDensity_closed_formula L D μrel h55 h56
    (Section07.topProduct_ne_one_of_smoothness_and_centre L D terminal le_rfl tangentCriterion
      (Foundations.ReductiveGroups.centreCriterion_charTwo κ))

end LocalDensityMass.Manuscript.Section08
