import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentProductSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.OddComponents.OddComponentBetaSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupCentres.UVarietyProductSmoothnessAndCentre
import LocalDensityMass.Foundations.GroupCentres.FiniteExtensionWitnessSmoothnessAndCentre

/-! The special-fibre structure theorem under the smoothness and centre criteria.
It gives component group splittings and a product decomposition of the variety U. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local instance specialFibreComponentsGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance residualComponentsGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance reducedKernelComponentsGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance specialFibreComponentLabelsGroup : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance evenComponentLabelDecidable : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance evenComponentLabelGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
  (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup
local instance oddComponentLabelDecidable (b : ℕ) : DecidableEq (ULift.{u} (Fin b → Multiplicative (ZMod 2))) := Classical.decEq _
local instance oddComponentLabelGroup (b : ℕ) : GrpObj (AffineEtaleReduction.affine (A := κ)
  (ULift.{u} (Fin b → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup
local instance identityKernelGroupObj : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance specialFibreGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance residualTargetGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
include Smoothness ReductiveGroups

/-- The special-fibre structure theorem gives both component group isomorphisms,
odd-class field generation, the variety product for U, and even-word lifts over finite
extensions. -/
theorem special_fibre_of_smoothness_and_centre :
    ∃ β : ℕ, β ≤ (L.oddResidualIndices D).card ∧
      (IsMonHom (L.componentSequenceSectionOfSmoothness D m hm Smoothness) ∧
        L.componentSequenceSectionOfSmoothness D m hm Smoothness ≫
          L.ambientComponentsToResidual D m hm = 𝟙 _) ∧
      (∀ i : ↑(L.evenResidualIndices D),
        L.evenComponentSectionHom D m hm (L.residualDicksonStandardBasis D i) =
          L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) ∧
      Nonempty {e : L.reducedKernelComponentInvariantScheme D m hm ⊗
        AffineEtaleReduction.affine (A := κ)
          (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) ≅
            L.componentTargetObject D m // IsMonHom e.hom ∧ IsMonHom e.inv ∧
          e.hom = (fst _ _ ≫ L.reducedKernelComponentsToAmbient D m hm) *
            (snd _ _ ≫ L.componentDicksonSection D m hm) ∧
          e.hom ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness = snd _ _} ∧
      Nonempty {e : AffineEtaleReduction.affine (A := κ)
        (ULift.{u} (Fin β → Multiplicative (ZMod 2)) → κ) ≅
          L.reducedKernelComponentInvariantScheme D m hm // IsMonHom e.hom ∧ IsMonHom e.inv} ∧
      (∀ (E : Type u) [Field E] [Algebra κ E], Subgroup.closure (Set.range
        (fun i : ↑(L.oddResidualIndices D) => AffineEtaleReduction.affineMap (Algebra.ofId κ E) ≫
          L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i)) = ⊤) ∧
      ((∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ≤ n * (n - 1) / 2) ∧
      ((((n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2 : ℕ) : WithBot ENat) +
          topologicalKrullDim (L.residualProductTarget D).left) =
            topologicalKrullDim (L.componentResidueObject D m).left) ∧
      Nonempty (FiniteAffineSpaceCoordinates.coordinateAlgebra κ
        (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D),
          L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ⊗
            L.reducedKernelComponentInvariantScheme D m hm ≅
              L.residualReducedKernelObject D m hm) ∧
      (∀ (E : Type u) [Field E] [Algebra κ E] [FiniteDimensional κ E]
        (y : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualProductTarget D),
        ∃ b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)),
        ∃ g0 : AffineEtaleReduction.affine (A := κ) E ⟶ L.identityKernelObject D m,
          (L.evenResidueWordFieldPoint D m E b ≫ L.residualProductMap D m hm) ≫
            L.residualComponentProjection D = y ≫ L.residualComponentProjection D ∧
          (L.evenResidueWordFieldPoint D m E b * (g0 ≫ L.identityKernelInclusion D m)) ≫
            L.residualProductMap D m hm = y) := by
  obtain ⟨t,ht,hbound,hsub⟩ := L.u0_numeric_dimension_data_of_smoothness D m hm Smoothness
  have hdim := (L.u0_numericAffineSpace_exponent_dimH_of_smoothness D m hm Smoothness).trans
    (L.componentResidueObject_dimension D m hm).symm
  refine ⟨L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups,
    L.uComponentBeta_le_odd_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
    ⟨L.componentSequenceSection_isMonHom_of_smoothness D m hm Smoothness,
      L.componentSequenceSection_right_of_smoothness D m hm Smoothness⟩,
    (fun i => L.evenComponentSectionHom_basis D m hm i),
    ⟨⟨L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups,
      ⟨(L.componentProductIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1,
       (L.componentProductIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).2,
       L.componentProductIso_hom_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
       L.componentProductIso_projection_of_smoothness_and_centre D m hm Smoothness ReductiveGroups⟩⟩⟩,
    ⟨⟨L.uBinaryComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups,
      L.uBinaryComponentSchemeIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups⟩⟩,
    (fun E _ _ => L.oddUComponent_field_generated_of_smoothness_and_centre D m hm Smoothness ReductiveGroups E),
    hbound,hdim,
    ⟨L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups⟩,?_⟩
  intro E _ _ _ y
  obtain ⟨b,g0,hb,hg⟩ := L.special_fibre_finiteExtension_word_witness_of_smoothness_and_centre D m hm Smoothness ReductiveGroups E y
  exact ⟨b,g0,hb,hg⟩
end LocalDensityMass.BasedLattice
