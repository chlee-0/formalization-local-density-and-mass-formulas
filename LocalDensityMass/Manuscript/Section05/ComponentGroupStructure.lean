import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveCentreCharTwo
import LocalDensityMass.Foundations.GroupCentres.QuotientCentreCentre
import LocalDensityMass.Foundations.Smoothness.TangentSmoothness
import LocalDensityMass.Foundations.GroupSchemes.TopIndependence
import LocalDensityMass.Foundations.GroupCentres.SpecialFibreSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.HyperbolicReflectionComponents

/-! The original whole centre and body statements under the
characteristic-two whole-ideal centralizer premise. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti
open scoped CategoryTheory.Obj CategoryTheory.MonObj BigOperators

namespace LocalDensityMass.BasedLattice

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local notation "wholeCentralizerCharTwo" =>
  @LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ReductiveBorelIntersectionTorus.maximalTorusSelfCentralizing_charTwo

section Quotient

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance f08DischargeQuotientGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm

local instance f08DischargeQuotientAffine :
    IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1

local instance f08DischargeWholeCentreGroup :
    GrpObj (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) :=
  AffineCenter.centerGroup _

local instance f08DischargeWholeCentreAffine :
    IsAffine (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- The original whole centre of Q satisfies the geometric basis criterion
under the characteristic-two whole-ideal centralizer premise. -/
theorem quotientWholeCentre_geometric_groupLikeBasis_of_maximalTorusCentralizer_charTwo
    (hB : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
      (H : FiniteTypeCommHopfAlgCat.{u, u} K),
      reductiveCommHopfAlgProperty K H → Foundations.ReductiveGroups.MaximalTorusSelfCentralizing K H) :
    ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis
      (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) :=
  L.quotientWholeCentre_geometric_groupLikeBasis_of_centre D m hm
    (Foundations.ReductiveGroups.centreCriterion_of_maximalTorusCentralizer_charTwo κ hB)

/-- The original whole centre of Q satisfies the geometric basis criterion. -/
theorem quotientWholeCentre_geometric_groupLikeBasis :
    ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis
      (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) :=
  L.quotientWholeCentre_geometric_groupLikeBasis_of_maximalTorusCentralizer_charTwo D m hm wholeCentralizerCharTwo

end Quotient

section BodyStatements

variable (hB : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
  (H : FiniteTypeCommHopfAlgCat.{u, u} K),
  reductiveCommHopfAlgProperty K H → Foundations.ReductiveGroups.MaximalTorusSelfCentralizing K H)

local notation "provedF07" => Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)
local notation "providedF08" => Foundations.ReductiveGroups.centreCriterion_of_maximalTorusCentralizer_charTwo κ hB

include hB

-- Specialize the result types to the smoothness and centre criteria.

/-- The original component sequence and finite-extension surjectivity of the restricted group map. -/
theorem component_quotientof_maximalTorusCentralizer_charTwo
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    type_of% (L.component_quotientof_smoothness_and_centre D m hm provedF07 providedF08) :=
  L.component_quotientof_smoothness_and_centre D m hm provedF07 providedF08

/-- The component splitting and finite-extension lifting in the special-fibre structure theorem. -/
theorem special_fibre_of_maximalTorusCentralizer_charTwo
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    type_of% (L.special_fibre_of_smoothness_and_centre D m hm provedF07 providedF08) :=
  L.special_fibre_of_smoothness_and_centre D m hm provedF07 providedF08

/-- The component equality on the original lattice and its one-plane sum. -/
theorem hyperbolicOddComponentLabel_of_maximalTorusCentralizer_charTwo
    (s mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    type_of% (L.hyperbolicOddComponentLabel D s mL mM hmL provedF07 providedF08) :=
  L.hyperbolicOddComponentLabel D s mL mM hmL provedF07 providedF08

/-- The integral isometry from the relation on the ordered set of odd components. -/
theorem twistIntegralIsometry_exists_of_maximalTorusCentralizer_charTwo
    (mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    type_of% (L.twistIntegralIsometry_exists_of_nativeRelation D mL mM hmL provedF07 providedF08) :=
  L.twistIntegralIsometry_exists_of_nativeRelation D mL mM hmL provedF07 providedF08

/-- The original native odd label equality under one rescaling edge. -/
theorem oddUComponentLabel_rescaling_of_maximalTorusCentralizer_charTwo
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    type_of% (L.oddUComponentLabel_rescaling_of_smoothness_and_centre D m hm provedF07 providedF08) :=
  L.oddUComponentLabel_rescaling_of_smoothness_and_centre D m hm provedF07 providedF08

/-- The relation kernel in the same native finite Boolean module. -/
theorem relationEvaluation_ker_eq_of_maximalTorusCentralizer_charTwo
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    type_of% (L.relationEvaluation_ker_eq_of_smoothness_and_centre D m hm provedF07 providedF08) :=
  L.relationEvaluation_ker_eq_of_smoothness_and_centre D m hm provedF07 providedF08

/-- The exact native component count with the original indicator cutoff. -/
theorem uComponentBeta_eq_indicator_sum_of_maximalTorusCentralizer_charTwo
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    type_of% (L.uComponentBeta_eq_indicator_sum_of_smoothness_and_centre D m hm provedF07 providedF08) :=
  L.uComponentBeta_eq_indicator_sum_of_smoothness_and_centre D m hm provedF07 providedF08

end BodyStatements

section ComponentSplitting

open CartesianMonoidalCategory

attribute [local instance] specialFibreComponentsGroup residualComponentsGroup reducedKernelComponentsGroup
  specialFibreComponentLabelsGroup evenComponentLabelDecidable evenComponentLabelGroup oddComponentLabelDecidable
  oddComponentLabelGroup identityKernelGroupObj specialFibreGroup residualTargetGroup

theorem special_fibre_component_group_structure
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    ∃ β : ℕ, β ≤ (L.oddResidualIndices D).card ∧
      (IsMonHom (L.componentSequenceSectionOfSmoothness D m hm
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))) ∧
        L.componentSequenceSectionOfSmoothness D m hm
            (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)) ≫
          L.ambientComponentsToResidual D m hm = 𝟙 _) ∧
      (∀ i : ↥(L.evenResidualIndices D),
        L.evenComponentSectionHom D m hm (L.residualDicksonStandardBasis D i) =
          L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) ∧
      Nonempty {e : L.reducedKernelComponentInvariantScheme D m hm ⊗
        AffineEtaleReduction.affine (A := κ)
          (ULift.{u} ((i : ↥(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) ≅
            L.componentTargetObject D m // IsMonHom e.hom ∧ IsMonHom e.inv ∧
          e.hom = (fst _ _ ≫ L.reducedKernelComponentsToAmbient D m hm) *
            (snd _ _ ≫ L.componentDicksonSection D m hm) ∧
          e.hom ≫ L.componentDicksonMapOfSmoothness D m hm
              (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ)) = snd _ _} ∧
      Nonempty {e : AffineEtaleReduction.affine (A := κ)
        (ULift.{u} (Fin β → Multiplicative (ZMod 2)) → κ) ≅
          L.reducedKernelComponentInvariantScheme D m hm //
            IsMonHom e.hom ∧ IsMonHom e.inv} ∧
      (∀ (E : Type u) [Field E] [Algebra κ E], Subgroup.closure (Set.range
        (fun i : ↥(L.oddResidualIndices D) => AffineEtaleReduction.affineMap (Algebra.ofId κ E) ≫
          L.oddUComponentPointOfSmoothnessAndCentre D m hm
            (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
            (Foundations.ReductiveGroups.centreCriterion_charTwo κ) i)) = ⊤) ∧
      ((∑ j : ↥(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ≤ n * (n - 1) / 2) ∧
      ((((n * (n - 1) / 2 - ∑ j : ↥(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2 : ℕ) : WithBot ENat) +
          topologicalKrullDim (L.residualProductTarget D).left) =
            topologicalKrullDim (L.componentResidueObject D m).left) ∧
      Nonempty (FiniteAffineSpaceCoordinates.coordinateAlgebra κ
        (n * (n - 1) / 2 - ∑ j : ↥(L.residualIndices D),
          L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ⊗
            L.reducedKernelComponentInvariantScheme D m hm ≅
              L.residualReducedKernelObject D m hm) ∧
      (∀ (E : Type u) [Field E] [Algebra κ E] [FiniteDimensional κ E]
        (y : AffineEtaleReduction.affine (A := κ) E ⟶ L.residualProductTarget D),
        ∃ b : ULift.{u} ((i : ↥(L.evenResidualIndices D)) → Multiplicative (ZMod 2)),
        ∃ g0 : AffineEtaleReduction.affine (A := κ) E ⟶ L.identityKernelObject D m,
          (L.evenResidueWordFieldPoint D m E b ≫ L.residualProductMap D m hm) ≫
            L.residualComponentProjection D = y ≫ L.residualComponentProjection D ∧
          (L.evenResidueWordFieldPoint D m E b * (g0 ≫ L.identityKernelInclusion D m)) ≫
            L.residualProductMap D m hm = y) :=
  L.special_fibre_of_maximalTorusCentralizer_charTwo D wholeCentralizerCharTwo m hm

end ComponentSplitting

section HyperbolicExtension

attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaPiUGroup nativeOddBetaLabelsGroup

theorem in_characteristic_two_hyperbolicOddComponentLabel
    (s mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    ∀ (hmM : (multiHyperbolicSum D L (fun _ : Fin 1 => s)).geometricDilatationStage_identityDefect D 0 ≤ mM)
      (j : ↥(L.oddResidualIndices D)),
      L.hyperbolicComponentLabelHom D s mL mM hmL
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) hmM
        (L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) j) =
        (multiHyperbolicSum D L (fun _ : Fin 1 => s)).oddUComponentLabelOfSmoothnessAndCentre D mM hmM
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) (L.hyperbolicOddIndex D s j) :=
  L.hyperbolicOddComponentLabel_of_maximalTorusCentralizer_charTwo D wholeCentralizerCharTwo s mL mM hmL

end HyperbolicExtension

section AuxiliaryPlaneTwist

attribute [local instance] nativeTopPrimeField

theorem twistIntegralIsometry_exists_charTwo
    (mL mM : ℕ) (hmL : L.geometricDilatationStage_identityDefect D 0 ≤ mL) :
    ∀ (T : Finset ℕ) (hT : T ⊆ L.oddResidualIndices D)
      (hmM : (multiHyperbolicSum D L (fun j : Fin T.card =>
        ((T.orderIsoOfFin rfl) j).val)).geometricDilatationStage_identityDefect D 0 ≤ mM)
      (τ : A) (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1)
      (relation :
        letI nativeGroup := L.uComponentCommGroupOfSmoothnessAndCentre D mL hmL
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ)
        (∏ j : ↥T, L.oddUComponentLabelOfSmoothnessAndCentre D mL hmL
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) ⟨j.val, hT j.property⟩) = 1),
      let t : Fin T.card → ℕ := fun j => ((T.orderIsoOfFin rfl) j).val
      ∃ φ : latticeTwistDescendedRing D L t mM τ →ₐ[A] A,
        ∃ e : (multiTwistedSum D L t τ).IntegralIsometry (multiHyperbolicSum D L t),
          (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap).map (algebraMap A (TwistRing τ)) =
            ((multiHyperbolicSum D L t).stageNaivePoint D mM
              ((latticeTwistFixedPointEquiv D L t mM τ).symm φ).1).matrix * twistMatrixP D L t τ :=
  L.twistIntegralIsometry_exists_of_maximalTorusCentralizer_charTwo D wholeCentralizerCharTwo mL mM hmL

end AuxiliaryPlaneTwist

section RelationKernel

attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaLabelsFinite nativeTopPrimeTwo

theorem relationEvaluation_ker_eq
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI nativeGroup : CommGroup
        (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
      L.uComponentCommGroupOfSmoothnessAndCentre D m hm
        (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
        (Foundations.ReductiveGroups.centreCriterion_charTwo κ)
    letI nativeModule : Module (ZMod 2)
        (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ)
          (L.residualReducedKernelObject D m hm))) :=
      FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ)
          (L.residualReducedKernelObject D m hm))
        (L.uComponent_mul_self_of_smoothness_and_centre D m hm
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ))
    LinearMap.ker (L.relationEvaluationOfSmoothnessAndCentre D m hm
        (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
        (Foundations.ReductiveGroups.centreCriterion_charTwo κ)) =
      (L.canonicalComponentRelations D).relationSpace :=
  L.relationEvaluation_ker_eq_of_maximalTorusCentralizer_charTwo D wholeCentralizerCharTwo m hm

end RelationKernel

open Classical in
theorem componentBeta_eq_indicator_sum
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.uComponentBetaOfSmoothnessAndCentre D m hm
        (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
        (Foundations.ReductiveGroups.centreCriterion_charTwo κ) =
      (L.oddResidualIndices D).card -
        ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
          D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 :=
  L.uComponentBeta_eq_indicator_sum_of_maximalTorusCentralizer_charTwo D wholeCentralizerCharTwo m hm

attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine
  nativeOddBetaUFinite nativeOddBetaPiUGroup
  nativeOddBetaPiGGroup nativeOddBetaLabelsGroup
  nativeOddBetaLabelsFinite nativeOddBetaLabelsFintype
  nativeOddBetaLabelsDecidable nativeOddBetaFunctionGroup

theorem oddUComponentLabel_rescaling
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (i : ℕ) (hi : L.RescalingCondition D i) :
    ∃ (h₁ : i ∈ L.oddResidualIndices D) (h₂ : i + 2 ∈ L.oddResidualIndices D),
      L.oddUComponentLabelOfSmoothnessAndCentre D m hm
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) ⟨i, h₁⟩ =
        L.oddUComponentLabelOfSmoothnessAndCentre D m hm
          (Foundations.Smoothness.tangentSmoothnessCriterion (AlgebraicClosure κ))
          (Foundations.ReductiveGroups.centreCriterion_charTwo κ) ⟨i + 2, h₂⟩ := by
  have h := L.reflectionComponentElement_rescaling D m i hi
  exact ⟨h.1, h.2.1, L.oddUComponentLabel_rescaling_of_maximalTorusCentralizer_charTwo
    D wholeCentralizerCharTwo m hm i hi h.1 h.2.1⟩

end LocalDensityMass.BasedLattice
