import LocalDensityMass.Foundations.Representations.FiniteTraceCharacter
import LocalDensityMass.Geometry.Components.OddComponents.GaussTwistContrast
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RelationQuotient
import LocalDensityMass.Geometry.Components.OddComponents.TwistIsometry

/-! The least-index Gauss contradiction on the path-top labels. -/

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

local instance nativeTopPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance nativeTopPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

local notation "NativeLabels" => ComponentGalois.Labels (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)
local notation "nativeCommGroup" => L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
local notation "nativeSquareOne" => L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
local notation "oddLabel" => L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups

set_option maxHeartbeats 1000000 in
/-- A nonempty subset of path tops has nontrivial product. -/
theorem topProduct_ne_one_of_smoothness_and_centre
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
    L.twistIntegralIsometry_exists_of_nativeRelation D m mM hm Smoothness ReductiveGroups T hOdd le_rfl τ hτ relation
  have hmin := (L.mem_topIndices D (T.min' hne)).mp (hT (Finset.min'_mem T hne))
  exact (no_integralIsometry_of_not_rescaling D L T hne (T.min' hne) rfl hmin.2 τ hτ)
    ⟨LinearMap.toMatrix' e.toLinearEquiv.toLinearMap,
      (Matrix.isUnit_iff_isUnit_det _).mpr e.coordinate_det_isUnit, e.gram_congruence.symm⟩

set_option maxHeartbeats 1000000 in
/-- The top labels are independent in the finite-Boolean module. -/
theorem topLabels_linearIndependent_of_product_ne_one
    (topProduct : ∀ (T : Finset ℕ), T ⊆ L.topIndices D → T.Nonempty →
      ∀ hOdd : T ⊆ L.oddResidualIndices D,
        letI : CommGroup NativeLabels := nativeCommGroup
        (∏ i : ↥T, oddLabel ⟨i.val, hOdd i.property⟩) ≠ 1) :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun i : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩)) := by
  classical
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  let topLabel (i : ↥(L.topIndices D)) : NativeLabels :=
    oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩
  change LinearIndependent F₂ (fun i => Additive.ofMul (topLabel i))
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have cases2 (z : F₂) : z = 0 ∨ z = 1 := by
    have hz := ZMod.val_lt z
    have hv : z.val = 0 ∨ z.val = 1 := by omega
    rcases hv with h | h
    · exact Or.inl ((ZMod.val_eq_zero z).mp h)
    · exact Or.inr ((ZMod.val_eq_one (by decide : 1 < 2) z).mp h)
  by_contra hj
  let support := Finset.univ.filter (fun i => c i = 1)
  have hjSupport : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cases2 _).resolve_left hj⟩
  let valEmbedding : ↥(L.topIndices D) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let T := support.map valEmbedding
  have hne : T.Nonempty := ⟨j.val, Finset.mem_map.mpr ⟨j, hjSupport, rfl⟩⟩
  have hT : T ⊆ L.topIndices D := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have hOdd : T ⊆ L.oddResidualIndices D :=
    fun i hi => ((L.mem_topIndices D i).mp (hT hi)).1
  have hsum : (∑ i ∈ support, Additive.ofMul (topLabel i)) = 0 := by
    calc
      _ = ∑ i ∈ support, c i • Additive.ofMul (topLabel i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hci : c i = 1 := (Finset.mem_filter.mp hi).2
        rw [hci, one_smul]
      _ = ∑ i, c i • Additive.ofMul (topLabel i) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hci : c i = 0 := (cases2 _).resolve_right
          (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        rw [hci, zero_smul]
      _ = 0 := hc
  have hprod : (∏ i ∈ support, topLabel i) = 1 := by
    simpa only [toMul_sum, toMul_ofMul, toMul_zero] using congrArg Additive.toMul hsum
  let e : ↥support ≃ ↥T :=
    Equiv.ofBijective (fun i => ⟨i.val.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩)
      ⟨fun i a h => Subtype.ext (valEmbedding.injective (congrArg (fun j : ↥T => j.val) h)), by
        intro i
        obtain ⟨a, ha, he⟩ := Finset.mem_map.mp i.property
        exact ⟨⟨a, ha⟩, Subtype.ext he⟩⟩
  refine (topProduct T hT hne hOdd) ?_
  calc
    _ = ∏ i : ↥support, topLabel i.val := by
      exact (Fintype.prod_equiv e (fun i : ↥support => topLabel i.val)
        (fun i : ↥T => oddLabel ⟨i.val, hOdd i.property⟩) (fun _ => rfl)).symm
    _ = ∏ i ∈ support, topLabel i := Finset.prod_coe_sort support topLabel
    _ = 1 := hprod

/-- The top labels are independent in the finite-Boolean module. -/
theorem topLabels_linearIndependent_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun i : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩)) :=
  L.topLabels_linearIndependent_of_product_ne_one D m hm Smoothness ReductiveGroups
    (L.topProduct_ne_one_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

/-- The rescaling relations generate the full space of relations. -/
theorem relationEvaluation_ker_eq_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearMap.ker (L.relationEvaluationOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) =
      (L.canonicalComponentRelations D).relationSpace :=
  L.relationEvaluation_ker_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    (L.topLabels_linearIndependent_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

open Classical in
/-- The component exponent with the indicator-sum cutoff. -/
theorem uComponentBeta_eq_indicator_sum_of_top_independence
    (hTop :
      letI : CommGroup NativeLabels := nativeCommGroup
      letI : Module F₂ (Additive NativeLabels) :=
        FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
      LinearIndependent F₂ (fun i : ↥(L.topIndices D) =>
        Additive.ofMul (oddLabel ⟨i.val, ((L.mem_topIndices D i.val).mp i.property).1⟩))) :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups =
      (L.oddResidualIndices D).card -
        ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
          D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 := by
  classical
  have hcount : L.rescalingIndices D =
      (Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
        D.ramificationIndex - 1)).filter (L.RescalingCondition D) := by
    ext i
    rw [L.mem_rescalingIndices D, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by have := L.rescaling_index_bound D i h; omega, h⟩, And.right⟩
  rw [L.uComponentBeta_eq_odd_sub_rescaling_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    hTop,
    hcount]
  simp only [Finset.sum_boole, Nat.cast_id]

open Classical in
/-- The component exponent with the indicator-sum cutoff. -/
theorem uComponentBeta_eq_indicator_sum_of_smoothness_and_centre :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups =
      (L.oddResidualIndices D).card -
        ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
          D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 :=
  L.uComponentBeta_eq_indicator_sum_of_top_independence D m hm Smoothness ReductiveGroups
    (L.topLabels_linearIndependent_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

end LocalDensityMass.BasedLattice
