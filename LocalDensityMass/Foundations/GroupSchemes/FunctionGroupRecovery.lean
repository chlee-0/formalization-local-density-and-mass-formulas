import LocalDensityMass.Foundations.GroupSchemes.ResidueRecoveryGroup
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.FiniteFunctionGroupReflectionCore

/-! Finite-function target group and same Pi recovery.
All laws follow from quotient operations and true point maps. -/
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
local instance nativeFunctionRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeFunctionRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeFunctionResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeFunctionResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativeFunctionKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeFunctionKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeFunctionSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeFunctionSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeFunctionFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeFunctionFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeFunctionFieldSMul : SMul E (L.residueFieldAlgebra D m E) := Algebra.toSMul
local instance nativeFunctionFieldModule : Module E (L.residueFieldAlgebra D m E) := Algebra.toModule
local instance nativeFunctionFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativeFunctionTargetCommRing : CommRing (L.componentFieldAlgebra D m E) :=
  L.componentFieldCommRing D m E
local instance nativeFunctionTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativeFunctionTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativeFunctionClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativeFunctionClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativeFunctionClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativeFunctionClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

/-- Finite-function target scheme group, from its quotient law. -/
def functionTargetGroup :
    GrpObj (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  FiniteFunctionGroup.schemeGroup
local instance nativeFunctionOwnGroup :
    GrpObj (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

/-- Whole point comparison retains exact class coefficients. -/
theorem componentPointCoordinates
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    ComponentAffine.fieldPointCoordinates (p ≫ L.componentGroupMap D m E) =
      (Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E)
        (ComponentPointGroup.projection _ p)).comp (L.componentRecovery D m E).toAlgHom := by
  rw [componentGroupMap_coordinates, ComponentAffine.fieldPointCoordinates_postcompose]
  exact L.comparison_point_hom D m E p

/-- Identity derives entire target recovery counit equality. -/
theorem componentRecovery_counit :
    (FiniteFunctionGroup.counit (k := E) (C := L.extendedComponentGroup D m E)).comp
      (L.componentRecovery D m E).toAlgHom =
    AffineEtaleReduction.counit (A := E) (L.componentFieldAlgebra D m E) := by
  letI := L.componentGroupMap_isMonHom D m E
  have h := L.componentPointCoordinates D m E
    (1 : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
  rw [MonObj.one_comp, ComponentAffine.fieldPointCoordinates_one, map_one] at h
  exact h.symm

/-- Every pair of classes derives its complete product equation. -/
theorem componentRecovery_product (c d : L.extendedComponentGroup D m E) :
    (Algebra.TensorProduct.productMap
      ((Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E) c).comp
        (L.componentRecovery D m E).toAlgHom)
      ((Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E) d).comp
        (L.componentRecovery D m E).toAlgHom)).comp
      (AffineEtaleReduction.comultiplication (A := E) (L.componentFieldAlgebra D m E)) =
    (Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E) (c*d)).comp
      (L.componentRecovery D m E).toAlgHom := by
  letI := L.componentGroupMap_isMonHom D m E
  obtain ⟨p, hp⟩ : ∃ p, ComponentPointGroup.projection (L.extendedGeometricGroup D m E) p = c :=
    Quotient.mk''_surjective c
  obtain ⟨q, hq⟩ : ∃ q, ComponentPointGroup.projection (L.extendedGeometricGroup D m E) q = d :=
    Quotient.mk''_surjective d
  have h := L.componentPointCoordinates D m E (p*q)
  rw [MonObj.mul_comp, ComponentAffine.fieldPointCoordinates_mul,
    componentPointCoordinates, componentPointCoordinates, map_mul, hp, hq] at h
  exact h

/-- Same entire target recovery iso, from function Spec to base-field quotient. -/
def functionRecoveryIso :
    AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E) ≅
      AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E) :=
  ComponentAffine.algebraIso (L.componentRecovery D m E)

/-- Hom group laws reflected by full function tensors, with all inputs constructed. -/
theorem functionRecoveryIso_isMonHom : IsMonHom (L.functionRecoveryIso D m E).hom :=
  FiniteFunctionGroup.isMonHom_of_evaluations (k := E)
    (C := L.extendedComponentGroup D m E) (B := L.componentFieldAlgebra D m E)
    (L.componentRecovery D m E).toAlgHom
    (L.componentRecovery_counit D m E) (L.componentRecovery_product D m E)

theorem functionRecoveryIso_inv_isMonHom : IsMonHom (L.functionRecoveryIso D m E).inv := by
  letI := L.functionRecoveryIso_isMonHom D m E
  infer_instance

/-- Target recovery point MulEquiv on every scheme test. -/
def functionRecoveryPoints (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) := by
  letI := L.functionRecoveryIso_isMonHom D m E
  exact ScalarFiber.postIsoPoints (L.functionRecoveryIso D m E) X

/-- Same idempotent comparison as a scheme map. -/
def functionGroupMap : L.extendedGeometricGroup D m E ⟶
    AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E) :=
  AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E)

/-- Entire comparison square retains the target group recovery. -/
theorem functionGroupMap_square :
    L.functionGroupMap D m E ≫ (L.functionRecoveryIso D m E).hom =
      L.componentGroupMap D m E := by
  change AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E) ≫
    AffineEtaleReduction.affineMap (L.componentRecovery D m E).toAlgHom = _
  rw [← AffineEtaleReduction.affineMap_comp, functionCoordinateMap_square_hom,
    componentGroupMap_coordinates]

theorem functionGroupMap_isMonHom : IsMonHom (L.functionGroupMap D m E) := by
  letI := L.componentGroupMap_isMonHom D m E
  letI := L.functionRecoveryIso_inv_isMonHom D m E
  have h : L.functionGroupMap D m E = L.componentGroupMap D m E ≫
      (L.functionRecoveryIso D m E).inv := by
    rw [← L.functionGroupMap_square D m E, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact CategoryTheory.instIsMonHomComp _ _

/-- Every point has its exact entire component evaluation after the group map. -/
theorem functionGroupMap_point
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    ComponentAffine.fieldPointCoordinates (p ≫ L.functionGroupMap D m E) =
      Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E) (ComponentPointGroup.projection _ p) := by
  change ComponentAffine.fieldPointCoordinates
    (p ≫ AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E)) = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose]
  apply AlgHom.ext
  intro f
  obtain ⟨z,rfl⟩ := (L.componentRecovery D m E).surjective f
  change ComponentAffine.fieldPointCoordinates p (L.functionCoordinateMap D m E
    (L.componentRecovery D m E z)) = _
  rw [functionCoordinateMap_square, comparison_point]
  rfl


/-- Every scheme test obtains the component group homomorphism. -/
def functionPoints (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) →*
      (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) := by
  letI := L.functionGroupMap_isMonHom D m E
  exact { toFun := fun p => p ≫ L.functionGroupMap D m E
          map_one' := MonObj.one_comp _
          map_mul' := fun p q => MonObj.mul_comp p q _ }

/-- All-test comparison retains its full Spec coordinate projection. -/
theorem functionPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.functionPoints D m E X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m E).toRingHom) := rfl

/-- The all-test recovery square retains the same group map. -/
theorem functionPoints_square (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.functionRecoveryPoints D m E X (L.functionPoints D m E X p) =
      L.componentPoints D m E X p := by
  change (p ≫ L.functionGroupMap D m E) ≫ (L.functionRecoveryIso D m E).hom = _
  rw [Category.assoc, functionGroupMap_square]
  rfl

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same canonical A-valued reflection has its entire target evaluation. -/
theorem functionGroupMap_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ComponentAffine.fieldPointCoordinates
      (L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
        (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E) =
    Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E)
      (L.extendedReflectionComponentElement D m E j hj) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.functionGroupMap_point D m E _
end Reflections

end LocalDensityMass.BasedLattice
