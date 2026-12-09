import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldNaturality
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentClassFieldEquivalence

/-! Same component group identity/tower laws. All point extensions
use retained scalar pullback groups and the canonical tensor isomorphism;
all further fields are unrestricted and reflections remain points. -/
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
local instance classNaturalRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance classNaturalRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance classNaturalGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance classNaturalRingGroup : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :=
  by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance classNaturalFiniteType : Algebra.FiniteType (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRing_finiteType D m
local instance classNaturalComponentGroup : _root_.Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m


local instance classNaturalOldIsoHom : IsMonHom (L.geometricComponentRingGroupIso D m).hom :=
  L.geometricComponentRingGroupIso_isMonHom D m
local instance classNaturalOldIsoInv : IsMonHom (L.geometricComponentRingGroupIso D m).inv :=
  L.geometricComponentRingGroupIso_inv_isMonHom D m
local instance classNaturalIdentityRight : Algebra (AlgebraicClosure κ)
    (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] AlgebraicClosure κ) := Algebra.TensorProduct.rightAlgebra
local instance classNaturalIdentityGroup : GrpObj (L.extendedGeometricGroup D m (AlgebraicClosure κ)) :=
  L.extendedGeometricGroupObject D m (AlgebraicClosure κ)
local instance classNaturalIdentityHom : IsMonHom
    (ComponentFieldTower.identityIso (k := AlgebraicClosure κ) (B := L.geometricComponentRing D m)).hom :=
  ComponentFieldGroup.identityIso_isMonHom
local instance classNaturalIdentityInv : IsMonHom
    (ComponentFieldTower.identityIso (k := AlgebraicClosure κ) (B := L.geometricComponentRing D m)).inv := inferInstance
variable (K E : Type u) [Field K] [Field E]
  [Algebra (AlgebraicClosure κ) K] [Algebra (AlgebraicClosure κ) E]
local instance classNaturalRightK : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance classNaturalRightE : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance classNaturalGroupK : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance classNaturalGroupE : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E

/-- Transition between field-component groups. -/
def componentClassTransition : L.extendedComponentGroup D m K ≃* L.extendedComponentGroup D m E :=
  (L.componentFieldClassMulEquiv D m K).symm.trans (L.componentFieldClassMulEquiv D m E)

/-- Same component label is independent of the intermediate field. -/
theorem componentClassTransition_apply_equiv (c : L.geometricComponentGroup D m) :
    L.componentClassTransition D m K E (L.componentFieldClassMulEquiv D m K c) =
      L.componentFieldClassMulEquiv D m E c :=
  congrArg (L.componentFieldClassMulEquiv D m E)
    ((L.componentFieldClassMulEquiv D m K).symm_apply_apply c)

/-- Entire class transition retains same geometric labels. -/
theorem componentClassTransition_classes (c : L.extendedComponentGroup D m K) :
    L.geometricComponentsFieldEquiv D m E
      (L.extendedComponentClassesEquiv D m E (L.componentClassTransition D m K E c)) =
    L.geometricComponentsFieldEquiv D m K (L.extendedComponentClassesEquiv D m K c) := by
  obtain ⟨d, rfl⟩ := (L.componentFieldClassMulEquiv D m K).surjective c
  rw [L.componentClassTransition_apply_equiv, L.componentFieldClassMulEquiv_classes,
    L.componentFieldClassMulEquiv_classes]

/-- Identity transition on the field-component group. -/
theorem componentClassTransition_refl :
    L.componentClassTransition D m K K = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro c
  exact (L.componentFieldClassMulEquiv D m K).apply_symm_apply c

variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T]
local instance classNaturalRightT : Algebra T (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] T) :=
  Algebra.TensorProduct.rightAlgebra
local instance classNaturalGroupT : GrpObj (L.extendedGeometricGroup D m T) := L.extendedGeometricGroupObject D m T

/-- Complete transition composition, not only representative values. -/
theorem componentClassTransition_comp (c : L.extendedComponentGroup D m K) :
    L.componentClassTransition D m E T (L.componentClassTransition D m K E c) =
      L.componentClassTransition D m K T c := by
  change L.componentFieldClassMulEquiv D m T
    ((L.componentFieldClassMulEquiv D m E).symm
      (L.componentFieldClassMulEquiv D m E ((L.componentFieldClassMulEquiv D m K).symm c))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

section ScalarTower
variable [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]

/-- Every intermediate-field point extends by the retained canonical tower. -/
def extendedGeometricTowerPointMap : ComponentPointGroup.Points (L.extendedGeometricGroup D m K) →*
    ComponentPointGroup.Points (L.extendedGeometricGroup D m E) :=
  ComponentClassField.towerPointMap (k := AlgebraicClosure κ) (K := K) (E := E) (R := L.geometricComponentRing D m)

/-- Entire point extension is coherent through arbitrary further fields. -/
theorem extendedGeometricTowerPointMap_extendPoint
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.extendedGeometricTowerPointMap D m K E (L.extendedGeometricPointMap D m K p) =
      L.extendedGeometricPointMap D m E p :=
  ComponentClassField.towerPointMap_extendPoint (p ≫ (L.geometricComponentRingGroupIso D m).hom)

/-- Transition equals scalar extension on all intermediate-field points. -/
theorem componentClassTransition_projection
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    L.componentClassTransition D m K E (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (L.extendedGeometricTowerPointMap D m K E p) := by
  have h := ComponentClassField.towerClassEquiv_projection (k := AlgebraicClosure κ) (K := K) (E := E)
    (R := L.geometricComponentRing D m) p
  change (L.componentFieldClassMulEquiv D m E)
    ((L.componentFieldClassMulEquiv D m K).symm (ComponentPointGroup.projection _ p)) = _
  let e := ComponentPointGroup.isoEquiv (L.geometricComponentRingGroupIso D m)
  let gK := ComponentClassField.groupEquiv (k := AlgebraicClosure κ) (K := K)
    (R := L.geometricComponentRing D m)
  let gE := ComponentClassField.groupEquiv (k := AlgebraicClosure κ) (K := E)
    (R := L.geometricComponentRing D m)
  have hc := congrArg gE (e.apply_symm_apply (gK.symm (ComponentPointGroup.projection _ p)))
  exact hc.trans h
end ScalarTower

/-- Identity extension is the same source/tensor canonical group iso. -/
theorem componentFieldClassMulEquiv_identity (c : L.geometricComponentGroup D m) :
    L.componentFieldClassMulEquiv D m (AlgebraicClosure κ) c =
      (ComponentPointGroup.isoEquiv (L.geometricComponentRingGroupIso D m)).trans
        (ComponentPointGroup.isoEquiv (ComponentFieldTower.identityIso (k := AlgebraicClosure κ)
          (B := L.geometricComponentRing D m))) c := by
  change (ComponentPointGroup.isoEquiv (L.geometricComponentRingGroupIso D m)).trans
    (ComponentClassField.groupEquiv (k := AlgebraicClosure κ) (K := AlgebraicClosure κ) (R := L.geometricComponentRing D m)) c = _
  exact congrArg (fun e => e ((ComponentPointGroup.isoEquiv
    (L.geometricComponentRingGroupIso D m)) c))
    (ComponentClassField.groupEquiv_identity (k := AlgebraicClosure κ)
      (R := L.geometricComponentRing D m))

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Tower sends same canonical reflected point class to same new one. -/
theorem componentClassTransition_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentClassTransition D m K E (L.extendedReflectionComponentElement D m K j hj) =
      L.extendedReflectionComponentElement D m E j hj := by
  rw [← L.componentFieldClassMulEquiv_reflection D m K j hj,
    L.componentClassTransition_apply_equiv D m K E,
    L.componentFieldClassMulEquiv_reflection D m E j hj]
end Reflections
end LocalDensityMass.BasedLattice
