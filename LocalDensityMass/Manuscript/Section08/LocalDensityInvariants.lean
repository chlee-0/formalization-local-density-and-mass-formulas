import LocalDensityMass.Foundations.Smoothness.TangentSmoothness
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveCentreCharTwo
import LocalDensityMass.Invariants.SmoothStageCongruenceUniformity
import LocalDensityMass.LocalDensity.Dyadic.FirstResiduePoints
import LocalDensityMass.LocalDensity.Dyadic.ResiduePointEquivalence
import LocalDensityMass.Geometry.Residual.ResidualProductPoints
import LocalDensityMass.Geometry.Residual.ResidualProductFactors
import LocalDensityMass.LocalDensity.Dyadic.Density
import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength
import LocalDensityMass.Geometry.Kernel.IdentityComponent.ResidualKernelNumericDimensionSmoothness
import LocalDensityMass.Foundations.GroupCentres.SpecialFibreRationalCountSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupSchemes.TopIndependence
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Module

/-!
# From the physical volume to the local density formula

Combine `eq:smooth-model-density`, `eq:density-reduction`, and
`eq:local-density-invariants` using the volume comparison and the
independence of the path-top labels.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace LocalDensityMass.Manuscript.Section08

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "Q" k => (C →ₐ[A] CongruenceRing D.uniformizer (k + 1))

private def choReduction (k : ℕ) (x : X) : Q k :=
  (Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ (k + 1)})).comp x

/-- The Borel space of the whole-Cho integral points, using reduction
at every positive depth as in the smooth-model measure comparison. -/
abbrev choIntegralBorel : MeasurableSpace X :=
  @borel X (Section07.reductionUniformSpace (choReduction L D)).toTopologicalSpace

local instance localDensityInvariants_inst1 : MeasurableSpace X := choIntegralBorel L D

local notation "q" => Nat.card κ
local notation "N" => L.physicalLatticeExponent D
local notation "d" => orthogonalDimension n
local notation "kPoint" => AffineEtaleReduction.affine (A := κ) κ
local notation "terminal" => L.geometricDilatationStage_identityDefect D 0
local notation "tangentCriterion" =>
  Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)

/-- The measures on the whole Cho point space, with the first
reduction labels transported to the terminal residue scheme. -/
def CanonicalMeasureComparison (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (μrel : Measure X) : Prop :=
  let resLabel := (L.densityFirstResiduePointEquiv D).trans
    (L.densityResiduePointsEquiv D m hm)
  let residueMass := ENNReal.ofReal (((q : ℝ) ^ d)⁻¹)
  ∃ μcan : Measure X, IsFiniteMeasure μcan ∧
    (∀ (j : ℕ) (a : Q j),
      μcan {x | choReduction L D j x = a} = ENNReal.ofReal (((q : ℝ) ^ ((j + 1) * d))⁻¹)) ∧
    (∀ s : kPoint ⟶ L.componentResidueObject D m,
      μcan {x | resLabel (choReduction L D 0 x) = s} = residueMass) ∧
    μcan univ = (Nat.card (kPoint ⟶ L.componentResidueObject D m) : ℝ≥0∞) *
      residueMass ∧
    μrel = ((((q : ℝ≥0) ^ N) : ℝ≥0) : ℝ≥0∞) • μcan

/-- The subset-product condition on the path-top component labels. -/
abbrev TopProductNontrivial (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) : Prop :=
  type_of% (L.topProduct_ne_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

/-- Cho's formula uses the relative-form limit and the Borel comparison.
The limit uses the relative-form mass in whole Cho coordinates via
`densityStagePointEquiv` and
`geometricDilatationSource_smoothAlgebraIsometryEquiv`. -/
theorem density_hasLocalDensity_model
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (μrel : Measure X)
    (h55 : HasLocalDensity D L ((1 / 2 : ℝ) * (μrel univ).toReal))
    (h56 : CanonicalMeasureComparison L D m hm μrel) :
    HasLocalDensity D L
      ((1 / 2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D - (orthogonalDimension n : ℤ)) *
        (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
          L.componentResidueObject D m) : ℝ)) := by
  unfold CanonicalMeasureComparison at h56
  obtain ⟨μcan, _, _, _, hMass, hScale⟩ := h56
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.card_pos (α := κ))
  have hrel : (μrel univ).toReal = (q : ℝ) ^ (N - (d : ℤ)) *
      (Nat.card (kPoint ⟶ L.componentResidueObject D m) : ℝ) := by
    rw [hScale, Measure.smul_apply, smul_eq_mul, hMass]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_zpow,
      NNReal.coe_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hq.le _)),
      zpow_sub₀ hq.ne', zpow_natCast, div_eq_mul_inv]
    ring
  rw [hrel, ← mul_assoc] at h55
  exact h55

private theorem cancelResidueDimension {ι : Type u} [Fintype ι]
    (card : ℝ) (hcard : card ≠ 0) (exponent : ℤ) (groupDim : ℕ)
    (dim : ι → ℕ) (hDim : (∑ j, dim j) ≤ groupDim) :
    card ^ (exponent - (groupDim : ℤ)) * card ^ (groupDim - ∑ j, dim j) =
      card ^ exponent * ∏ j, card ^ (-(dim j : ℤ)) := by
  let targetDim : ℕ := ∑ j, dim j
  have hle : targetDim ≤ groupDim := hDim
  have hProd : (∏ j, card ^ (-(dim j : ℤ))) = card ^ (-(targetDim : ℤ)) := by
    simp_rw [zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hExp : exponent - (groupDim : ℤ) + ((groupDim - targetDim : ℕ) : ℤ) =
      exponent + -(targetDim : ℤ) := by
    rw [Nat.cast_sub hle]
    ring
  change card ^ (exponent - (groupDim : ℤ)) * card ^ (groupDim - targetDim) = _
  rw [hProd, ← zpow_natCast card (groupDim - targetDim),
    ← zpow_add₀ hcard, ← zpow_add₀ hcard, hExp]

private theorem half_mul_two_pow (β c : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ β * (2 : ℝ) ^ c = (2 : ℝ) ^ ((β : ℤ) + (c : ℤ) - 1) := by
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  rw [hhalf, ← zpow_natCast (2 : ℝ) β, ← zpow_natCast (2 : ℝ) c,
    ← zpow_add₀ htwo, ← zpow_add₀ htwo]
  congr 1
  ring

-- The split sign in each even factor is the trace sign on any given
-- symplectic basis by sourceDensity_residualEven_traceSign_eq_splitSign.
local notation "evenFactors" =>
  (∏ i ∈ L.evenResidualIndices D,
    (1 - (L.densityResidualSplitSign D i : ℝ) *
      (q : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
    (pFactor q (L.residualDimension D i / 2 - 1) : ℝ))
local notation "oddFactors" =>
  (∏ i ∈ L.oddResidualIndices D, (pFactor q (L.residualDimension D i / 2) : ℝ))

set_option maxHeartbeats 1000000 in
private theorem smoothModelMass_eq_closedFactors (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    let β := L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
    (1 / 2 : ℝ) * (q : ℝ) ^ (N - (d : ℤ)) *
      (Nat.card (kPoint ⟶ L.componentResidueObject D m) : ℝ) =
      (2 : ℝ) ^ ((β : ℤ) + (L.evenResidualCount D : ℤ) - 1) *
        (q : ℝ) ^ N * evenFactors * oddFactors := by
  intro β
  let c := L.evenResidualCount D
  let dim (j : ↥(L.residualIndices D)) : ℕ :=
    L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2
  let h : ℕ := ∑ j, dim j
  let points (j : ↥(L.residualIndices D)) : ℝ :=
    Nat.card (kPoint ⟶ L.residualProductFamily D j)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  obtain ⟨_, _, hdim, _⟩ :=
    L.residualKernel_numeric_dimension_data_of_smoothness D m hm (AlgebraicClosure κ) Smoothness
  have hh : h ≤ d := hdim
  have hCount : (Nat.card (kPoint ⟶ L.componentResidueObject D m) : ℝ) =
      (2 : ℝ) ^ β * (q : ℝ) ^ (d - h) *
        (Nat.card (kPoint ⟶ L.residualProductTarget D) : ℝ) := by
    have hc := congrArg (fun z : ℕ => (z : ℝ))
      (L.special_fibre_rationalPoints_card_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    simpa only [β, h, dim, orthogonalDimension, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.card_eq_fintype_card] using hc
  have hPoints : (Nat.card (kPoint ⟶ L.residualProductTarget D) : ℝ) = ∏ j, points j := by
    have hc := congrArg (fun z : ℕ => (z : ℝ)) (L.card_residualProductPoints D)
    simpa only [points, Nat.cast_prod] using hc
  have hCancel : (q : ℝ) ^ (N - (d : ℤ)) * (q : ℝ) ^ (d - h) =
      (q : ℝ) ^ N * ∏ j : ↥(L.residualIndices D), (q : ℝ) ^ (-(dim j : ℤ)) :=
    cancelResidueDimension (q : ℝ) hq N d dim hh
  have hClosed : (∏ j : ↥(L.residualIndices D), (q : ℝ) ^ (-(dim j : ℤ)) * points j) =
      (2 : ℝ) ^ c * evenFactors * oddFactors := L.density_residualProduct_closed_factors D
  change _ = (2 : ℝ) ^ ((β : ℤ) + (c : ℤ) - 1) * (q : ℝ) ^ N * evenFactors * oddFactors
  rw [hCount, hPoints]
  calc
    _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ β) *
        ((q : ℝ) ^ (N - (d : ℤ)) * (q : ℝ) ^ (d - h)) * (∏ j, points j) := by ring
    _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ β) * (q : ℝ) ^ N *
        (∏ j : ↥(L.residualIndices D), (q : ℝ) ^ (-(dim j : ℤ)) * points j) := by
      rw [hCancel, Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [hClosed, ← half_mul_two_pow β c]; ring

open Classical in
/-- Count the special fibre, normalize the full residual product,
and use the path-top relations to substitute the exact component exponent. -/
theorem density_hasLocalDensity_invariants_of_centre
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
    (μrel : Measure X)
    (h55 : HasLocalDensity D L ((1 / 2 : ℝ) * (μrel univ).toReal))
    (h56 : CanonicalMeasureComparison L D terminal le_rfl μrel)
    (h53 : TopProductNontrivial L D terminal le_rfl tangentCriterion ReductiveGroups) :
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
  let m := terminal
  have hm : L.geometricDilatationStage_identityDefect D 0 ≤ m := le_rfl
  let Smoothness := tangentCriterion
  have hTopProduct : TopProductNontrivial L D m hm Smoothness ReductiveGroups := h53
  have hβ := L.uComponentBeta_eq_indicator_sum_of_top_independence D m hm Smoothness ReductiveGroups
    (L.topLabels_linearIndependent_of_product_ne_one D m hm Smoothness ReductiveGroups hTopProduct)
  have hd := density_hasLocalDensity_model L D m hm μrel h55 h56
  rw [smoothModelMass_eq_closedFactors L D m hm Smoothness ReductiveGroups, hβ] at hd
  exact hd

open Classical in
/-- The same Section 8 formula with the proved characteristic-two centre criterion. -/
theorem density_hasLocalDensity_closed_formula
    (μrel : Measure X)
    (h55 : HasLocalDensity D L ((1 / 2 : ℝ) * (μrel univ).toReal))
    (h56 : CanonicalMeasureComparison L D terminal le_rfl μrel)
    (h53 : TopProductNontrivial L D terminal le_rfl tangentCriterion
      (Foundations.ReductiveGroups.centreCriterion_charTwo κ)) :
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
  density_hasLocalDensity_invariants_of_centre L D
    (Foundations.ReductiveGroups.centreCriterion_charTwo κ) μrel h55 h56 h53

end LocalDensityMass.Manuscript.Section08
