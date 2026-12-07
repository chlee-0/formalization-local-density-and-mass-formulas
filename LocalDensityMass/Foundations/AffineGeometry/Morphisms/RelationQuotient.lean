import LocalDensityMass.Foundations.GroupCentres.RescalingLabelsSmoothnessAndCentre
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The canonical rescaling quotient on the odd labels. The comparison
with the entire component space uses independence of the top labels. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj

universe u
namespace LocalDensityMass.BasedLattice

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] nativeOddBetaUGroup nativeOddBetaUAffine nativeOddBetaUFinite
  nativeOddBetaLabelsFinite

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local notation "P" => L.canonicalComponentRelations D
local notation "NativeLabels" => ComponentGalois.Labels (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)
local notation "nativeCommGroup" => L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
local notation "nativeSquareOne" => L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
local notation "oddLabel" => L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
/-- Linear evaluation on the odd generators. -/
def relationEvaluationOfSmoothnessAndCentre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    (P).Exponents →ₗ[F₂] Additive NativeLabels :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  { toFun := fun b => ∑ i, b i • Additive.ofMul (oddLabel i)
    map_add' := by
      intro b d
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro a b
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, ← smul_smul] }

local notation "evaluation" => L.relationEvaluationOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups

/-- Each odd basis vector evaluates to its label. -/
theorem relationEvaluation_single_of_smoothness_and_centre (i : (P).oddIndices) :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    evaluation (Pi.single i 1) = Additive.ofMul (oddLabel i) :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  by
    change (∑ j : (P).oddIndices, (Pi.single i 1 : (P).Exponents) j • Additive.ofMul (oddLabel j)) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_apply, hji]
    · simp

/-- Every rescaling edge vanishes in the evaluation. -/
theorem canonicalRelationSpace_le_relationKernel_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    (P).relationSpace ≤ LinearMap.ker evaluation :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  by
    classical
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨h₁, h₂⟩ := (P).edge_endpoints i.val i.property
    let j : (P).oddIndices := ⟨i.val, h₁⟩
    let k : (P).oddIndices := ⟨i.val + 2, h₂⟩
    have hedge : (P).edgeVector i = Pi.single j 1 + Pi.single k 1 := by
      funext x
      change (if x.val = j.val then 1 else 0) + (if x.val = k.val then 1 else 0) = _
      simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]
    have hlabel : oddLabel j = oddLabel k :=
      L.oddUComponentLabel_rescaling_of_smoothness_and_centre D m hm Smoothness ReductiveGroups i.val
        ((L.mem_rescalingIndices D i.val).mp i.property) h₁ h₂
    have hzero : Additive.ofMul (oddLabel k) + Additive.ofMul (oddLabel k) = 0 := by
      simpa only [_root_.ofMul_mul, _root_.ofMul_one] using
        congrArg Additive.ofMul (nativeSquareOne (oddLabel k))
    change evaluation ((P).edgeVector i) = 0
    rw [hedge, map_add,
      L.relationEvaluation_single_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
      L.relationEvaluation_single_of_smoothness_and_centre D m hm Smoothness ReductiveGroups, hlabel]
    exact hzero

/-- The odd labels generate the entire label space. -/
theorem relationEvaluation_surjective_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    Function.Surjective evaluation :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  by
    let image : Subgroup NativeLabels := (evaluation).range.toAddSubgroup.toSubgroup'
    have hle : Subgroup.closure (Set.range oddLabel) ≤ image := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change Additive.ofMul (oddLabel i) ∈ (evaluation).range
      exact ⟨Pi.single i 1, L.relationEvaluation_single_of_smoothness_and_centre D m hm Smoothness ReductiveGroups i⟩
    intro x
    have hx : x.toMul ∈ image :=
      hle (L.oddUComponentLabels_generate_of_smoothness_and_centre D m hm Smoothness ReductiveGroups ▸
        Subgroup.mem_top x.toMul)
    exact hx

private def nativeRelationDescended :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    (P).ComponentQuotient →ₗ[F₂] Additive NativeLabels :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  (P).relationSpace.liftQ evaluation
    (L.canonicalRelationSpace_le_relationKernel_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

local notation "descended" => L.nativeRelationDescended D m hm Smoothness ReductiveGroups

private theorem nativeRelationDescended_bijective :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun j : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨j.val, ((L.mem_topIndices D j.val).mp j.property).1⟩)) →
      Function.Bijective descended :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  fun hTop => by
    letI : Module.Finite F₂ (Additive NativeLabels) := Module.Finite.of_finite
    have h₁ : L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≤ (L.topIndices D).card :=
      L.uComponentBeta_le_top_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    have h₂ : (L.topIndices D).card ≤ L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups := by
      simpa only [uComponentBetaOfSmoothnessAndCentre, FiniteBooleanGroup.beta,
        Fintype.card_coe] using hTop.fintype_card_le_finrank
    have hdim : Module.finrank F₂ (P).ComponentQuotient = Module.finrank F₂ (Additive NativeLabels) := by
      change _ = L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
      rw [L.canonicalRelationQuotient_finrank D, ← L.topIndices_card D]
      exact le_antisymm h₂ h₁
    have hsurj : Function.Surjective descended := by
      intro x
      obtain ⟨b, hb⟩ := L.relationEvaluation_surjective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups x
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      simpa only [nativeRelationDescended, Submodule.liftQ_apply] using hb
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- Independence at the path tops identifies the entire kernel. -/
theorem relationEvaluation_ker_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun j : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨j.val, ((L.mem_topIndices D j.val).mp j.property).1⟩)) →
      LinearMap.ker evaluation = (P).relationSpace :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  fun hTop => by
    refine le_antisymm ?_ (L.canonicalRelationSpace_le_relationKernel_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    intro b hb
    apply (Submodule.Quotient.mk_eq_zero (P).relationSpace).mp
    apply (L.nativeRelationDescended_bijective D m hm Smoothness ReductiveGroups hTop).1
    calc
      descended (Submodule.Quotient.mk b) = evaluation b := rfl
      _ = 0 := hb
      _ = descended 0 := (map_zero descended).symm

/-- The equivalence induced by the evaluation on the canonical quotient. -/
def relationQuotientEquivOfSmoothnessAndCentre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun j : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨j.val, ((L.mem_topIndices D j.val).mp j.property).1⟩)) →
      (P).ComponentQuotient ≃ₗ[F₂] Additive NativeLabels :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  fun hTop =>
    LinearEquiv.ofBijective descended (L.nativeRelationDescended_bijective D m hm Smoothness ReductiveGroups hTop)

/-- β equals the number of odd indices minus the number of rescaling edges. -/
theorem uComponentBeta_eq_odd_sub_rescaling_of_smoothness_and_centre :
    letI : CommGroup NativeLabels := nativeCommGroup
    letI : Module F₂ (Additive NativeLabels) :=
      FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
    LinearIndependent F₂ (fun j : ↥(L.topIndices D) =>
      Additive.ofMul (oddLabel ⟨j.val, ((L.mem_topIndices D j.val).mp j.property).1⟩)) →
      L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups =
        (L.oddResidualIndices D).card - (L.rescalingIndices D).card :=
  letI : CommGroup NativeLabels := nativeCommGroup
  letI : Module F₂ (Additive NativeLabels) :=
    FiniteBooleanGroup.module (C := NativeLabels) nativeSquareOne
  fun hTop => by
    change Module.finrank F₂ (Additive NativeLabels) = _
    rw [← (L.relationQuotientEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups hTop).finrank_eq,
      L.canonicalRelationQuotient_finrank D]

end LocalDensityMass.BasedLattice
