import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClassFieldEquivalence
import LocalDensityMass.Geometry.Components.RationalDescent.GeometricComponentFieldEquiv

/-! Extended field-point component group and MulEquiv
from same group. No component group is transferred along a set
equivalence; new rational coverage and class labels come from points. -/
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
local instance classFieldRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance classFieldRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance classFieldGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance classFieldRingGroup : GrpObj (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) :=
  by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance classFieldFiniteType : Algebra.FiniteType (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRing_finiteType D m
local instance classFieldComponentGroup : _root_.Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m

/-- Group/tensor Spec iso, with scalar map. -/
def geometricComponentRingGroupIso :
    L.geometricModelGroup D m ≅
      AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  by
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    exact GroupFiberNeighborhood.tensorOverIso (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

theorem geometricComponentRingGroupIso_isMonHom : IsMonHom (L.geometricComponentRingGroupIso D m).hom :=
  CategoryTheory.isMonHom_ofIso (L.geometricComponentRingGroupIso D m)

theorem geometricComponentRingGroupIso_inv_isMonHom : IsMonHom (L.geometricComponentRingGroupIso D m).inv := by
  letI := L.geometricComponentRingGroupIso_isMonHom D m
  infer_instance

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance classFieldExtendedAlgebra : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :=
  Algebra.TensorProduct.rightAlgebra

/-- Right field-extension group scheme of same geometric ring. -/
abbrev extendedGeometricGroup :=
  AffineEtaleReduction.affine (A := E) (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E)

/-- Existing tensor pullback group. No set transfer or group-law input. -/
def extendedGeometricGroupObject : GrpObj (L.extendedGeometricGroup D m E) :=
  GroupFiberNeighborhood.tensorGroup (A := AlgebraicClosure κ) (L.geometricComponentRing D m) E

local instance classFieldExtendedGroup : GrpObj (L.extendedGeometricGroup D m E) :=
  L.extendedGeometricGroupObject D m E

/-- E-rational point congruence quotient of extended group. -/
abbrev extendedComponentGroup := ComponentPointGroup.Group (L.extendedGeometricGroup D m E)

def extendedComponentGroupStructure : _root_.Group (L.extendedComponentGroup D m E) := inferInstance

/-- Scalar extension of every group point. -/
def extendedGeometricPointMap : ComponentPointGroup.Points (L.geometricModelGroup D m) →*
    ComponentPointGroup.Points (L.extendedGeometricGroup D m E) := by
  letI := L.geometricComponentRingGroupIso_isMonHom D m
  exact (ComponentClassField.extendPoint (k := AlgebraicClosure κ) (K := E)
    (R := L.geometricComponentRing D m)).comp
      (ComponentPointGroup.pointsMap (L.geometricComponentRingGroupIso D m).hom)

/-- Class group MulEquiv: old group iso then extension hom. -/
def componentFieldClassMulEquiv : L.geometricComponentGroup D m ≃* L.extendedComponentGroup D m E := by
  letI := L.geometricComponentRingGroupIso_isMonHom D m
  letI := L.geometricComponentRingGroupIso_inv_isMonHom D m
  exact (ComponentPointGroup.isoEquiv (L.geometricComponentRingGroupIso D m)).trans
    (ComponentClassField.groupEquiv (k := AlgebraicClosure κ) (K := E)
      (R := L.geometricComponentRing D m))

/-- Every class maps by the same entire scalar-extended point. -/
theorem componentFieldClassMulEquiv_projection
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.componentFieldClassMulEquiv D m E (L.componentProjection D m p) =
      ComponentPointGroup.projection (L.extendedGeometricGroup D m E)
        (L.extendedGeometricPointMap D m E p) := rfl

/-- Extended group is finite from same old group equivalence. -/
theorem extendedComponentGroup_finite : Finite (L.extendedComponentGroup D m E) := by
  letI := L.componentGroup_finite D m
  exact Finite.of_injective (L.componentFieldClassMulEquiv D m E).symm
    (L.componentFieldClassMulEquiv D m E).symm.injective

/-- Every new component has an E-rational point; E need not be closed. -/
theorem extendedComponentClasses_surjective : Function.Surjective
    (ComponentPointGroup.classes (L.extendedGeometricGroup D m E)) :=
  ComponentClassField.extended_classes_surjective (k := AlgebraicClosure κ) (K := E)
    (R := L.geometricComponentRing D m)

/-- New component group agrees with same left-tensor classes. -/
def extendedComponentClassesEquiv :
    L.extendedComponentGroup D m E ≃ L.extendedGeometricComponents D m E :=
  (Equiv.ofBijective (ComponentPointGroup.classes (L.extendedGeometricGroup D m E))
    ⟨ComponentPointGroup.classes_injective _, L.extendedComponentClasses_surjective D m E⟩).trans
      (ClopenComponents.homeoEquivalence (PrimeSpectrum.homeomorphOfRingEquiv
        (Algebra.TensorProduct.commRight (AlgebraicClosure κ) E (L.geometricComponentRing D m)).symm.toRingEquiv))
/-- Same rebuilt component group has every geometric class label. -/
theorem componentFieldClassMulEquiv_classes
    (c : L.geometricComponentGroup D m) :
    L.geometricComponentsFieldEquiv D m E
      (L.extendedComponentClassesEquiv D m E (L.componentFieldClassMulEquiv D m E c)) =
    L.componentClassesEquiv D m c := by
  refine Quotient.inductionOn c ?_
  intro p
  have h := ComponentClassField.extendPoint_class (k := AlgebraicClosure κ) (K := E)
    (R := L.geometricComponentRing D m) (p ≫ (L.geometricComponentRingGroupIso D m).hom)
  change (ClopenComponents.homeoEquivalence (L.componentPrimeHomeomorph D m).symm)
      (ComponentClassField.components (k := AlgebraicClosure κ) (K := E)
        (ComponentPointGroup.pointClass _ (ComponentClassField.extendPoint (K := E)
          (p ≫ (L.geometricComponentRingGroupIso D m).hom)))) = _
  rw [h]
  change ConnectedComponents.mk
      ((L.geometricComponentSpecIso D m).inv
        ((L.geometricComponentSpecIso D m).hom (p.left (IsLocalRing.closedPoint (AlgebraicClosure κ))))) = _
  exact congrArg ConnectedComponents.mk
    ((L.geometricComponentSpecIso D m).schemeIsoToHomeo.symm_apply_apply
      (p.left (IsLocalRing.closedPoint (AlgebraicClosure κ))))

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Scalar extension of same source A-valued canonical reflection point. -/
def extendedReflectionComponentElement (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.extendedComponentGroup D m E := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact ComponentPointGroup.projection (L.extendedGeometricGroup D m E)
    (L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)))

/-- Same MulEquiv preserves reflected elements as points. -/
theorem componentFieldClassMulEquiv_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentFieldClassMulEquiv D m E (L.reflectionComponentElement D m j hj) =
      L.extendedReflectionComponentElement D m E j hj := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.componentFieldClassMulEquiv_projection D m E _

/-- Reflection label survives through same geometric class bijection. -/
theorem extendedReflectionComponentElement_class (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.geometricComponentsFieldEquiv D m E
      (L.extendedComponentClassesEquiv D m E (L.extendedReflectionComponentElement D m E j hj)) =
    L.canonicalSourceReflectionClass D m j hj := by
  rw [← L.componentFieldClassMulEquiv_reflection D m E j hj,
    L.componentFieldClassMulEquiv_classes D m E, L.reflectionComponentElement_class D m j hj]
/-- The same extended reflected element retains its whole involution law. -/
theorem extendedReflectionComponentElement_mul_self (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.extendedReflectionComponentElement D m E j hj *
      L.extendedReflectionComponentElement D m E j hj = 1 := by
  rw [← L.componentFieldClassMulEquiv_reflection D m E j hj, ← map_mul,
    L.reflectionComponentElement_mul_self D m j hj, map_one]
end Reflections

end LocalDensityMass.BasedLattice
