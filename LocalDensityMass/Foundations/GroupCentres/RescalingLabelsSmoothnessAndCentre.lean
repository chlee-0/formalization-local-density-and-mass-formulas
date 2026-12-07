import LocalDensityMass.Geometry.Components.OddComponents.OddComponentBetaSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.OddComponents.RescalingComponentElement
import LocalDensityMass.Geometry.Components.OddComponents.RescalingComponentTops

/-! Component edge relations for `lem:beta-rescaling-relations` and the
upper half of `thm:exact-component-order`. The same constructed source classes
satisfy c_i = c_(i+2) whenever ℓ_i = 1 (`reflectionComponentElement_rescaling`).
The odd points of π₀(U) map into that group through the closed
immersion of component schemes, so their labels satisfy the same edge law. Every
odd label then equals the label at the top of its rescaling path, and the β is at most #I_odd − #{i : ℓ_i = 1}. Independence (the reverse inequality) is a
separate open source step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaPiUGroup nativeOddBetaPiGGroup nativeOddBetaLabelsGroup nativeOddBetaLabelsFinite
  nativeOddBetaLabelsFintype nativeOddBetaLabelsDecidable nativeOddBetaFunctionGroup
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

/-- The odd component points at i and i+2 agree when ℓ_i = 1. -/
theorem oddUComponentPoint_rescaling_of_smoothness_and_centre (i : ℕ)
    (hi : L.RescalingCondition D i) (h₁ : i ∈ L.oddResidualIndices D)
    (h₂ : i + 2 ∈ L.oddResidualIndices D) :
    L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨i, h₁⟩ =
      L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨i + 2, h₂⟩ := by
  have hc := L.reducedKernelComponentsToAmbient_closed_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  have hmono : Mono (L.reducedKernelComponentsToAmbient D m hm) := by
    letI := hc
    exact Over.mono_of_mono_left _
  have he := (L.reflectionComponentElement_rescaling D m i hi).2.2
    (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  have hcomp := (L.oddUComponentPoint_triangle_of_smoothness_and_centre D m hm Smoothness ReductiveGroups ⟨i, h₁⟩).trans
    ((congrArg (L.constantRationalLabelPoint D m hm) he).trans
      (L.oddUComponentPoint_triangle_of_smoothness_and_centre D m hm Smoothness ReductiveGroups ⟨i + 2, h₂⟩).symm)
  exact hmono.right_cancellation _ _ hcomp

/-- The odd labels satisfy the source edge law c_i = c_(i+2) for ℓ_i = 1. -/
theorem oddUComponentLabel_rescaling_of_smoothness_and_centre (i : ℕ)
    (hi : L.RescalingCondition D i) (h₁ : i ∈ L.oddResidualIndices D)
    (h₂ : i + 2 ∈ L.oddResidualIndices D) :
    L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨i, h₁⟩ =
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨i + 2, h₂⟩ := by
  simp only [oddUComponentLabelOfSmoothnessAndCentre,
    L.oddUComponentPoint_rescaling_of_smoothness_and_centre D m hm Smoothness ReductiveGroups i hi h₁ h₂]

/-- Every odd label equals the label at the top of its rescaling path. -/
theorem oddUComponentLabel_eq_componentTop_of_smoothness_and_centre
    (i : ↑(L.oddResidualIndices D)) :
    L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i =
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
        ⟨L.componentTop D i.val,
          ((L.mem_topIndices D _).mp (L.componentTop_mem_topIndices D i.val i.property)).1⟩ := by
  classical
  let f : ℕ → ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm) := fun j =>
    if h : j ∈ L.oddResidualIndices D then
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨j, h⟩
    else L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i
  have hf : ∀ j ∈ L.rescalingIndices D, f j = f (j + 2) := by
    intro j hj
    have hr := (L.mem_rescalingIndices D j).mp hj
    obtain ⟨h₁, h₂⟩ := L.rescalingCondition_odd_endpoints D j hr
    have e₁ : f j = L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨j, h₁⟩ :=
      dif_pos h₁
    have e₂ : f (j + 2) =
        L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ⟨j + 2, h₂⟩ := dif_pos h₂
    exact e₁.trans ((L.oddUComponentLabel_rescaling_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
      j hr h₁ h₂).trans e₂.symm)
  have h := L.eq_componentTop_of_rescaling_invariant D f hf i.val
  have htop :=
    ((L.mem_topIndices D _).mp (L.componentTop_mem_topIndices D i.val i.property)).1
  have e₃ : f i.val = L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i :=
    dif_pos i.property
  have e₄ : f (L.componentTop D i.val) =
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
        ⟨L.componentTop D i.val, htop⟩ := dif_pos htop
  exact e₃.symm.trans (h.trans e₄)

/-- The labels at the path tops already generate the label group. -/
theorem topUComponentLabels_generate_of_smoothness_and_centre :
    Subgroup.closure (Set.range (fun t : ↥(L.topIndices D) =>
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
        ⟨t.val, ((L.mem_topIndices D t.val).mp t.property).1⟩)) = ⊤ := by
  apply top_unique
  rw [← L.oddUComponentLabels_generate_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  apply Subgroup.subset_closure
  exact ⟨⟨L.componentTop D i.val, L.componentTop_mem_topIndices D i.val i.property⟩,
    (L.oddUComponentLabel_eq_componentTop_of_smoothness_and_centre D m hm Smoothness ReductiveGroups i).symm⟩

/-- β is at most the number of rescaling-path tops. -/
theorem uComponentBeta_le_top_of_smoothness_and_centre :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≤ (L.topIndices D).card := by
  letI : CommGroup (ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)) :=
    L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : AddCommGroup (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm))) :=
    @Additive.addCommGroup _ (L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : Module (ZMod 2) (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm))) :=
    FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm))
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
  simpa only [uComponentBetaOfSmoothnessAndCentre, Fintype.card_coe] using
    (FiniteBooleanGroup.beta_le
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
      (fun t : ↥(L.topIndices D) =>
        L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
          ⟨t.val, ((L.mem_topIndices D t.val).mp t.property).1⟩)
      (L.topUComponentLabels_generate_of_smoothness_and_centre D m hm Smoothness ReductiveGroups))

/-- Upper half of `thm:exact-component-order`: β ≤ #I_odd − #{i : ℓ_i = 1}. -/
theorem uComponentBeta_le_odd_sub_rescaling_of_smoothness_and_centre :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≤
      (L.oddResidualIndices D).card - (L.rescalingIndices D).card := by
  rw [← L.topIndices_card D]
  exact L.uComponentBeta_le_top_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
end LocalDensityMass.BasedLattice
