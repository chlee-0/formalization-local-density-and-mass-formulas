import LocalDensityMass.Foundations.FiniteGroups.SemilinearPointFamiliesCore
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTowerPointsScheme

/-! Identity/composition/left action on same point groups,
with whole coordinates and equivariant component projection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance nativePointFamilyRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativePointFamilyRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativePointFamilyResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativePointFamilyResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativePointFamilyKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativePointFamilyKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativePointFamilySourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativePointFamilySourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativePointFamilyFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativePointFamilyFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativePointFamilyFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativePointFamilyTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativePointFamilyTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativePointFamilyTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativePointFamilyClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativePointFamilyClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativePointFamilyClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativePointFamilyClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance nativePointFamilyFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance nativePointFamilyOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance nativePointFamilyResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

/-- Same entire source recovery retains scalar identity. -/
theorem scalarRingEquiv_refl :
    L.scalarRingEquiv D m E (AlgEquiv.refl : E ≃ₐ[κ] E) = RingEquiv.refl _ := by
  let e := (L.residueRecovery D m E).toRingEquiv
  apply RingEquiv.ext
  intro z
  change e (TensorScalarComponent.ringEquiv (L.componentResidueRing D m)
    (AlgEquiv.refl : E ≃ₐ[κ] E) (e.symm z)) = z
  have h := congrArg
    (fun f : (L.componentResidueRing D m ⊗[κ] E) ≃+*
        (L.componentResidueRing D m ⊗[κ] E) => f (e.symm z))
    (TensorScalarComponent.ringEquiv_refl (L.componentResidueRing D m) (E := E))
  exact (congrArg e h).trans (e.apply_symm_apply z)

/-- Whole scalar tensors retain the recovered composition. -/
theorem scalarRingEquiv_trans (σ τ : E ≃ₐ[κ] E) :
    L.scalarRingEquiv D m E (σ.trans τ) =
      (L.scalarRingEquiv D m E σ).trans (L.scalarRingEquiv D m E τ) := by
  let e := (L.residueRecovery D m E).toRingEquiv
  let s : (E ≃ₐ[κ] E) → (L.residueFieldAlgebra D m E ≃+*
      L.residueFieldAlgebra D m E) :=
    fun ρ => TensorScalarComponent.ringEquiv (L.componentResidueRing D m) ρ
  have h : s (σ.trans τ) = (s σ).trans (s τ) :=
    TensorScalarComponent.ringEquiv_trans (L.componentResidueRing D m) σ τ
  exact (congrArg (SemilinearRecovery.conjugate e) h).trans
    (SemilinearRecovery.conjugate_trans e (s σ) (s τ))

/-- Entire point identity, reflected by all affine coordinates. -/
theorem scalarPoints_refl
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.scalarPoints D m E (AlgEquiv.refl : E ≃ₐ[κ] E) p = p := by
  apply SemilinearPointFamily.points_ext
  intro z
  rw [scalarPoints_coordinates, scalarRingEquiv_refl]
  rfl

/-- All points satisfy the same contravariant scalar composition. -/
theorem scalarPoints_trans (σ τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.scalarPoints D m E (σ.trans τ) p =
      L.scalarPoints D m E σ (L.scalarPoints D m E τ p) := by
  apply SemilinearPointFamily.points_ext
  intro z
  rw [scalarPoints_coordinates, scalarPoints_coordinates,
    scalarPoints_coordinates, scalarRingEquiv_trans]
  rfl

/-- Real left action on the RETAINED point group, using inverse scalars. -/
def galoisPointAction :
    MulDistribMulAction (E ≃ₐ[κ] E) (ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) where
  smul τ p := L.scalarPoints D m E τ.symm p
  one_smul := L.scalarPoints_refl D m E
  mul_smul σ τ p := by
    change L.scalarPoints D m E ((τ.trans σ).symm) p = _
    have h : (τ.trans σ).symm = σ.symm.trans τ.symm := by
      ext a
      exact AlgEquiv.symm_trans_apply τ σ a
    rw [h, scalarPoints_trans]
    rfl
  smul_one τ := (L.scalarPoints D m E τ.symm).map_one
  smul_mul τ p q := (L.scalarPoints D m E τ.symm).map_mul p q

/-- Exact inverse-scalar convention on every point. -/
theorem galoisPointAction_smul (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    letI := L.galoisPointAction D m E
    τ • p = L.scalarPoints D m E τ.symm p := rfl

/-- Whole point coordinates retain the scalar action and source ring map. -/
theorem galoisPointAction_coordinates (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (z : L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :
    letI := L.galoisPointAction D m E
    ComponentAffine.fieldPointCoordinates (τ • p) z =
      τ (ComponentAffine.fieldPointCoordinates p (L.scalarRingEquiv D m E τ.symm z)) := by
  change ComponentAffine.fieldPointCoordinates (L.scalarPoints D m E τ.symm p) z = _
  rw [scalarPoints_coordinates, AlgEquiv.symm_symm]

/-- Congruence projection intertwines same point and component left actions. -/
theorem galoisPointAction_projection (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    letI := L.galoisPointAction D m E
    letI := L.schemeGaloisComponentAction D m E
    ComponentPointGroup.projection _ (τ • p) = τ • ComponentPointGroup.projection _ p := rfl

/-- Every Pi function evaluates equivariantly on the point action. -/
theorem galoisPointAction_pi (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisPointAction D m E
    letI := L.schemeGaloisComponentAction D m E
    ComponentAffine.fieldPointCoordinates (τ • p) (L.functionCoordinateMap D m E f) =
      f (τ • ComponentPointGroup.projection _ p) := by
  rw [functionCoordinateMap_evaluation, galoisPointAction_projection]

section ScalarTower
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance nativePointFamilyKappaK : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativePointFamilyKappaKTower : IsScalarTower κ (AlgebraicClosure κ) K :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativePointFamilyKRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativePointFamilyKGroup : GrpObj (L.extendedGeometricGroup D m K) :=
  L.extendedGeometricGroupObject D m K

/-- Same scalar point morphism intertwines the left point actions. -/
theorem galoisPointAction_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    letI := L.galoisPointAction D m K
    letI := L.galoisPointAction D m E
    τ • L.extendedGeometricTowerPointMap D m K E p =
      L.extendedGeometricTowerPointMap D m K E (σ • p) :=
  L.inverseScalarPoints_tower D m K E σ τ h p
end ScalarTower

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
local instance pointFamilyGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m

/-- The same canonical A-reflection point retains its fixed class under the point action. -/
theorem galoisPointAction_reflection_projection (τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.galoisPointAction D m E
    ComponentPointGroup.projection _ (τ • L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj))) =
      L.extendedReflectionComponentElement D m E j hj := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.galoisPointAction D m E
  letI := L.schemeGaloisComponentAction D m E
  rw [galoisPointAction_projection]
  change τ • L.extendedReflectionComponentElement D m E j hj = _
  exact L.scheme_galoisComponentAction_reflection D m E τ j hj

/-- All Pi coordinates of the acted same A-reflection point keep the reflection value. -/
theorem galoisPointAction_reflection_pi (τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) (f : L.extendedComponentGroup D m E → E) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.galoisPointAction D m E
    ComponentAffine.fieldPointCoordinates (τ • L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)))
      (L.functionCoordinateMap D m E f) =
    f (L.extendedReflectionComponentElement D m E j hj) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI := L.galoisPointAction D m E
  rw [functionCoordinateMap_evaluation, galoisPointAction_reflection_projection]
end Reflections
end LocalDensityMass.BasedLattice
