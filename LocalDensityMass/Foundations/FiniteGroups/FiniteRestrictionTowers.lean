import LocalDensityMass.Foundations.FiniteGroups.FiniteRestriction

/-! Closure/finite restrictions and same finite representations
are coherent through arbitrary compatible field towers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance finiteTowerRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance finiteTowerRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
variable (K E : Type u) [Field K] [Field E]
  [Algebra (AlgebraicClosure κ) K] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance finiteTowerKappaK : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance finiteTowerKappaE : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance finiteTowerRightK : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance finiteTowerRightE : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance finiteTowerGroupK : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance finiteTowerGroupE : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance finiteTowerClassesK : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance finiteTowerClassesE : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance finiteTowerGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance finiteTowerClasses : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m

omit [CharP κ 2] in
/-- Every old closure coefficient faithfully identifies compatible restrictions. -/
theorem closureRestriction_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    closureRestriction (κ := κ) E τ = closureRestriction (κ := κ) K σ := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (AlgebraicClosure κ) E).injective
  calc
    algebraMap (AlgebraicClosure κ) E (closureRestriction E τ x) =
        τ (algebraMap (AlgebraicClosure κ) E x) := (closureRestriction_compatibility E τ x).symm
    _ = τ (algebraMap K E (algebraMap (AlgebraicClosure κ) K x)) :=
      congrArg τ (IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E x)
    _ = algebraMap K E (σ (algebraMap (AlgebraicClosure κ) K x)) := h _
    _ = algebraMap K E (algebraMap (AlgebraicClosure κ) K (closureRestriction K σ x)) :=
      congrArg (algebraMap K E) (closureRestriction_compatibility K σ x)
    _ = algebraMap (AlgebraicClosure κ) E (closureRestriction K σ x) :=
      (IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _).symm

/-- Same finite restriction is independent of the intermediate compatible field. -/
theorem finiteRestriction_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    L.finiteRestriction D m E τ = L.finiteRestriction D m K σ := by
  change L.componentScalarRestriction D m (closureRestriction E τ) =
    L.componentScalarRestriction D m (closureRestriction K σ)
  rw [closureRestriction_tower K E σ τ h]

/-- Inverse restriction coherence follows from the same ordinary forward scalar equation. -/
theorem finiteRestriction_inverse_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    L.finiteRestriction D m E τ.symm = L.finiteRestriction D m K σ.symm :=
  L.finiteRestriction_tower D m K E σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h)

/-- All finite-field coefficients retain their complete field-tower inclusion. -/
theorem finiteRestriction_tower_coefficients (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (x : L.componentNormalField D m) :
    algebraMap (AlgebraicClosure κ) E (L.finiteRestriction D m E τ x : AlgebraicClosure κ) =
    algebraMap K E (algebraMap (AlgebraicClosure κ) K (L.finiteRestriction D m K σ x : AlgebraicClosure κ)) := by
  rw [L.finiteRestriction_tower D m K E σ τ h]
  exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _

/-- EXACT trivial restriction is retained across compatible towers, without representation faithfulness. -/
theorem finiteRestriction_tower_eq_one_iff (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    L.finiteRestriction D m E τ = 1 ↔ L.finiteRestriction D m K σ = 1 := by
  rw [L.finiteRestriction_tower D m K E σ τ h]

omit [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Every finite actor intertwines same class transition. -/
theorem finiteGaloisComponentRepresentation_tower
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (c : L.extendedComponentGroup D m K) :
    L.schemeFiniteGaloisComponentRepresentation D m E γ (L.componentClassTransition D m K E c) =
      L.componentClassTransition D m K E (L.schemeFiniteGaloisComponentRepresentation D m K γ c) := by
  obtain ⟨d, rfl⟩ := (L.componentFieldClassMulEquiv D m K).surjective c
  rw [componentClassTransition_apply_equiv, finiteGaloisComponentRepresentation_apply_fieldClass,
    finiteGaloisComponentRepresentation_apply_fieldClass, componentClassTransition_apply_equiv]

/-- Whole representation values keep the same finite factor across compatible fields. -/
theorem galoisComponentRepresentation_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (c : L.extendedComponentGroup D m K) :
    L.schemeGaloisComponentRepresentation D m E τ (L.componentClassTransition D m K E c) =
      L.componentClassTransition D m K E (L.schemeGaloisComponentRepresentation D m K σ c) := by
  rw [galoisComponentRepresentation_factor, galoisComponentRepresentation_factor]
  change L.schemeFiniteGaloisComponentRepresentation D m E (L.finiteRestriction D m E τ)
    (L.componentClassTransition D m K E c) =
      L.componentClassTransition D m K E
        (L.schemeFiniteGaloisComponentRepresentation D m K (L.finiteRestriction D m K σ) c)
  rw [L.finiteRestriction_tower D m K E σ τ h,
    finiteGaloisComponentRepresentation_tower]

/-- All Pi values on every extended intermediate point retain same finite actor. -/
theorem galoisPointAction_tower_finitePi (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisPointAction D m E
    ComponentAffine.fieldPointCoordinates (τ • L.extendedGeometricTowerPointMap D m K E p)
      (L.functionCoordinateMap D m E f) =
    f (L.componentClassTransition D m K E
      (L.schemeFiniteGaloisComponentRepresentation D m K
        (L.finiteRestriction D m K σ) (ComponentPointGroup.projection _ p))) := by
  letI := L.galoisPointAction D m E
  letI := L.schemeGaloisComponentAction D m E
  rw [functionCoordinateMap_evaluation, galoisPointAction_projection]
  rw [← componentClassTransition_projection]
  rw [← finiteGaloisComponentRepresentation_factor,
    L.finiteRestriction_tower D m K E σ τ h,
    finiteGaloisComponentRepresentation_tower]

section FurtherTower
variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T]
  [Algebra E T] [IsScalarTower (AlgebraicClosure κ) E T]
local instance finiteTowerKappaT : Algebra κ T :=
  ((algebraMap (AlgebraicClosure κ) T).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance finiteTowerRightT : Algebra T (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] T) :=
  Algebra.TensorProduct.rightAlgebra
local instance finiteTowerGroupT : GrpObj (L.extendedGeometricGroup D m T) := L.extendedGeometricGroupObject D m T
local instance finiteTowerClassesT : Group (L.extendedComponentGroup D m T) := L.extendedComponentGroupStructure D m T

/-- Two-step finite restriction equals same direct old-field restriction. -/
theorem finiteRestriction_three_fields (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a)) :
    L.finiteRestriction D m T υ = L.finiteRestriction D m K σ :=
  (L.finiteRestriction_tower D m E T τ υ hET).trans
    (L.finiteRestriction_tower D m K E σ τ hKE)

omit [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
  [Algebra E T] [IsScalarTower (AlgebraicClosure κ) E T] in
/-- Every finite actor satisfies the full three-field class coherence. -/
theorem finiteGaloisComponentRepresentation_three_fields
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (c : L.extendedComponentGroup D m K) :
    L.schemeFiniteGaloisComponentRepresentation D m T γ
      (L.componentClassTransition D m E T (L.componentClassTransition D m K E c)) =
    L.componentClassTransition D m K T (L.schemeFiniteGaloisComponentRepresentation D m K γ c) := by
  rw [finiteGaloisComponentRepresentation_tower,
    finiteGaloisComponentRepresentation_tower, componentClassTransition_comp]
end FurtherTower

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
omit [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E] in
/-- All finite actors preserve the same canonical reflection label through transitions. -/
theorem finiteGaloisComponentRepresentation_tower_reflection
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.schemeFiniteGaloisComponentRepresentation D m E γ
      (L.componentClassTransition D m K E (L.extendedReflectionComponentElement D m K j hj)) =
      L.extendedReflectionComponentElement D m E j hj := by
  rw [componentClassTransition_reflection, scheme_finiteGaloisComponentRepresentation_reflection]
end Reflections
end LocalDensityMass.BasedLattice
