import LocalDensityMass.Foundations.GroupSchemes.TopIndependence
import LocalDensityMass.Geometry.Components.OddComponents.TwistIsometryRestricted
import LocalDensityMass.GaussTwistContrastFibres

/-! The prescribed restricted Lang lift and companion Gauss signs on the original path tops. -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj

universe u

namespace LocalDensityMass.BasedLattice

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaLabelsFinite

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

local instance restrictedNativeTopPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance restrictedNativeTopPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

local notation "NativeLabels" => ComponentGalois.Labels (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)
local notation "nativeCommGroup" => L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
local notation "nativeSquareOne" => L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
local notation "oddLabel" => L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups

set_option maxHeartbeats 1000000 in
/-- A nonempty subset of actual path tops has nontrivial native product. -/
theorem sourceNativeTopProduct_ne_one_viaRestrictedTorsor
    (T : Finset ℕ) (hT : T ⊆ L.topIndices D) (hne : T.Nonempty)
    (hOdd : T ⊆ L.oddResidualIndices D) :
    letI : CommGroup NativeLabels := nativeCommGroup
    (∏ i : ↥T, oddLabel ⟨i.val, hOdd i.property⟩) ≠ 1 := by
  classical
  letI : CommGroup NativeLabels := nativeCommGroup
  change (∏ i : ↥T, oddLabel ⟨i.val, hOdd i.property⟩) = 1 → False
  intro relation
  obtain ⟨x, hx⟩ := FiniteTrace.trace_surjective κ 1
  obtain ⟨τ, hτx⟩ := D.reduction_surjective x
  have hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1 := by
    rw [hτx, hx]
  let t : Fin T.card → ℕ := fun a => ((T.orderIsoOfFin rfl) a).val
  let mM := (multiHyperbolicSum D L t).geometricDilatationStage_identityDefect D 0
  obtain ⟨_, e, _⟩ :=
    L.twistIntegralIsometry_exists_of_restrictedTorsor D m mM hm Smoothness ReductiveGroups T hOdd le_rfl τ hτ relation
  have hmin := (L.mem_topIndices D (T.min' hne)).mp (hT (Finset.min'_mem T hne))
  exact (no_integralIsometry_of_not_rescaling_via_fibres D L T hne (T.min' hne) rfl hmin.2 τ hτ)
    ⟨LinearMap.toMatrix' e.toLinearEquiv.toLinearMap,
      (Matrix.isUnit_iff_isUnit_det _).mpr e.coordinate_det_isUnit, e.gram_congruence.symm⟩

/-- The top labels are independent in the native finite-Boolean module. -/
theorem sourceNativeTopLabels_linearIndependent_viaRestrictedTorsor :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun i : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩)) :=
  L.topLabels_linearIndependent_of_product_ne_one D m hm Smoothness ReductiveGroups
    (L.sourceNativeTopProduct_ne_one_viaRestrictedTorsor D m hm Smoothness ReductiveGroups)

/-- The rescaling relations generate the full space of native relations. -/
theorem sourceNativeRelationEvaluation_ker_eq_viaRestrictedTorsor :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearMap.ker (L.relationEvaluationOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) =
      (L.canonicalComponentRelations D).relationSpace :=
  L.relationEvaluation_ker_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    (L.sourceNativeTopLabels_linearIndependent_viaRestrictedTorsor D m hm Smoothness ReductiveGroups)

open Classical in
/-- The component exponent with the indicator-sum cutoff. -/
theorem sourceUNativeComponentBeta_eq_indicator_sum_viaRestrictedTorsor :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups =
      (L.oddResidualIndices D).card -
        ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
          D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 :=
  L.uComponentBeta_eq_indicator_sum_of_top_independence D m hm Smoothness ReductiveGroups
    (L.sourceNativeTopLabels_linearIndependent_viaRestrictedTorsor D m hm Smoothness ReductiveGroups)

end LocalDensityMass.BasedLattice
