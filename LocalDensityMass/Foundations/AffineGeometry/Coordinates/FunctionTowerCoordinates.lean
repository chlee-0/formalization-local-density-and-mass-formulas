import LocalDensityMass.Foundations.FlatDescent.FunctionScalarCoordinates
import LocalDensityMass.Foundations.GroupSchemes.FunctionGroupRecovery
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentClassFieldNaturality
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentFieldTowerGroup

/-! Same function coordinate identity/tower maps retain full Pi
recoveries, class transitions and direct/iterated group structures. -/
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
local instance nativeTowerRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeTowerRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeTowerResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeTowerResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance nativeTowerKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeTowerKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeTowerSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance nativeTowerSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance nativeTowerFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance nativeTowerFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance nativeTowerFieldSMul : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
local instance nativeTowerFieldModule : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
local instance nativeTowerFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance nativeTowerTargetCommRing : CommRing (L.componentFieldAlgebra D m K) :=
  L.componentFieldCommRing D m K
local instance nativeTowerTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance nativeTowerTargetSMul : SMul K (L.componentFieldAlgebra D m K) := Algebra.toSMul
local instance nativeTowerTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativeTowerTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance nativeTowerClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance nativeTowerClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance nativeTowerClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance nativeTowerClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance nativeTowerOwnKGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance nativeTowerKappaKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance nativeTowerFunctionRight : Algebra E ((L.extendedComponentGroup D m K → K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeTowerFunctionGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.extendedComponentGroup D m K → K) E
local instance towerIteratedCommRing : CommRing
    (L.componentFieldAlgebra D m K ⊗[K] E) := Algebra.TensorProduct.instCommRing
local instance towerIteratedRight : Algebra E ((L.componentFieldAlgebra D m K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance towerIteratedGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.componentFieldAlgebra D m K) E

/-- Whole function recovery uses the class transition. -/
def functionTowerEquiv :
    (L.extendedComponentGroup D m K → K) ⊗[K] E ≃ₐ[E]
      (L.extendedComponentGroup D m E → E) :=
  FunctionScalar.recovery (L.componentClassTransition D m K E).toEquiv

omit [IsScalarTower (AlgebraicClosure κ) K E] in
theorem functionTowerEquiv_tmul (f : L.extendedComponentGroup D m K → K)
    (a : E) (c : L.extendedComponentGroup D m E) :
    L.functionTowerEquiv D m K E (f ⊗ₜ[K] a) c =
      a * algebraMap K E (f ((L.componentClassTransition D m K E).symm c)) :=
  FunctionScalar.recovery_tmul _ _ _ _

omit [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E] in
/-- All new values retain their same geometric class labels. -/
theorem functionTower_label (c : L.extendedComponentGroup D m E) :
    L.geometricComponentsFieldEquiv D m K
      (L.extendedComponentClassesEquiv D m K ((L.componentClassTransition D m K E).symm c)) =
    L.geometricComponentsFieldEquiv D m E (L.extendedComponentClassesEquiv D m E c) := by
  have h := L.componentClassTransition_classes D m K E ((L.componentClassTransition D m K E).symm c)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Entire function/Pi target recovery square, with all field coefficients. -/
theorem functionTower_recovery_square :
    (L.functionTowerEquiv D m K E).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom) =
    (L.componentRecovery D m E).toAlgHom.comp
      (L.componentFieldTowerEquiv D m K E).toAlgHom := by
  let leftMap := (L.functionTowerEquiv D m K E).toAlgHom.comp
    (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom)
  let rightMap := (L.componentRecovery D m E).toAlgHom.comp
    (L.componentFieldTowerEquiv D m K E).toAlgHom
  apply AlgHom.ext
  intro z
  change leftMap z = rightMap z
  induction z using TensorProduct.induction_on with
  | zero => exact leftMap.map_zero.trans rightMap.map_zero.symm
  | add x y hx hy =>
    exact (leftMap.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (rightMap.map_add x y).symm)
  | tmul w e =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact leftMap.map_zero.trans rightMap.map_zero.symm
    | add x y hx hy =>
      rw [TensorProduct.add_tmul]
      exact (leftMap.map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans (rightMap.map_add _ _).symm)
    | tmul b a =>
      funext c
      change L.functionTowerEquiv D m K E
        (L.componentRecovery D m K (b ⊗ₜ[κ] a) ⊗ₜ[K] e) c =
        L.componentRecovery D m E
          (L.componentFieldTowerEquiv D m K E ((b ⊗ₜ[κ] a) ⊗ₜ[K] e)) c
      rw [functionTowerEquiv_tmul, componentRecovery_tmul,
        componentFieldTowerEquiv_tmul, componentRecovery_tmul, map_mul,
        ← IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E,
        functionTower_label]
      rw [← mul_assoc, mul_comm e]

/-- COMPLETE canonical recovery is same tower and inverse scalar recovery. -/
theorem functionTower_hom :
    (L.functionTowerEquiv D m K E).toAlgHom =
    (L.componentRecovery D m E).toAlgHom.comp
      ((L.componentFieldTowerEquiv D m K E).toAlgHom.comp
        (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom)) := by
  apply AlgHom.ext
  intro z
  have h := congrArg (fun f : (L.componentFieldAlgebra D m K) ⊗[K] E →ₐ[E]
      (L.extendedComponentGroup D m E → E) =>
        f (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom z))
    (L.functionTower_recovery_square D m K E)
  change L.functionTowerEquiv D m K E
    (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom z)) = _ at h
  rw [← FunctionScalar.extendEquiv_hom, ← FunctionScalar.extendEquiv_symm_hom] at h
  change L.functionTowerEquiv D m K E
    ((FunctionScalar.extendEquiv (k := K) (K := E) (L.componentRecovery D m K))
      ((FunctionScalar.extendEquiv (k := K) (K := E) (L.componentRecovery D m K)).symm z)) =
    (L.componentRecovery D m E).toAlgHom
      ((L.componentFieldTowerEquiv D m K E).toAlgHom
        ((FunctionScalar.extendEquiv (k := K) (K := E) (L.componentRecovery D m K)).symm z)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

/-- Canonical function tower Spec iso, with its full E structure. -/
def functionTowerIso :
    AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E) ≅
      AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E) :=
  ComponentAffine.algebraIso (L.functionTowerEquiv D m K E)

/-- Group compatibility for direct and RETAINED iterated function groups. -/
theorem functionTowerIso_isMonHom : IsMonHom (L.functionTowerIso D m K E).hom := by
  letI : IsMonHom (AffineEtaleReduction.affineMap (L.componentRecovery D m K).symm.toAlgHom) :=
    L.functionRecoveryIso_inv_isMonHom D m K
  letI : IsMonHom (AffineEtaleReduction.affineMap
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom)) :=
    ComponentAffineField.coordinateMap_isMonHom E _
  letI := L.componentFieldTowerIso_isMonHom D m K E
  letI := L.functionRecoveryIso_isMonHom D m E
  change IsMonHom (AffineEtaleReduction.affineMap (L.functionTowerEquiv D m K E).toAlgHom)
  rw [functionTower_hom, AffineEtaleReduction.affineMap_comp]
  rw [AffineEtaleReduction.affineMap_comp
    (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom)
    (L.componentFieldTowerEquiv D m K E).toAlgHom]
  change IsMonHom ((L.functionRecoveryIso D m E).hom ≫
    ((L.componentFieldTowerIso D m K E).hom ≫ AffineEtaleReduction.affineMap
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).symm.toAlgHom)))
  exact CategoryTheory.instIsMonHomComp _ _

theorem functionTowerIso_inv_isMonHom : IsMonHom (L.functionTowerIso D m K E).inv := by
  letI := L.functionTowerIso_isMonHom D m K E
  infer_instance

def functionTowerPoints (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E)) := by
  letI := L.functionTowerIso_isMonHom D m K E
  exact ScalarFiber.postIsoPoints (L.functionTowerIso D m K E) X


/-- Entire canonical target Spec recovery square, with Pi field groups. -/
theorem functionTower_scheme_recovery_square :
    (L.functionTowerIso D m K E).hom ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E
        (L.componentRecovery D m K).toAlgHom) =
    (L.functionRecoveryIso D m E).hom ≫ (L.componentFieldTowerIso D m K E).hom := by
  exact FunctionScalar.schemeSquare (k := E)
    (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom)
    (L.functionTowerEquiv D m K E).toAlgHom
    (L.componentFieldTowerEquiv D m K E).toAlgHom
    (L.componentRecovery D m E).toAlgHom
    (L.functionTower_recovery_square D m K E)

omit [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Both E structure projections are the canonical ones. -/
theorem functionTowerIso_projection :
    (L.functionTowerIso D m K E).hom.left ≫
      (AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E)).hom =
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom :=
  (L.functionTowerIso D m K E).hom.w

omit [IsScalarTower (AlgebraicClosure κ) K E] in
theorem functionTowerIso_inv_projection :
    (L.functionTowerIso D m K E).inv.left ≫
      (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom =
    (AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E)).hom :=
  (L.functionTowerIso D m K E).inv.w

/-- Every scheme test retains the entire target recovery group square. -/
theorem functionTowerPoints_square (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.functionTowerPoints D m K E X p ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E
        (L.componentRecovery D m K).toAlgHom) =
    L.functionRecoveryPoints D m E X p ≫ (L.componentFieldTowerIso D m K E).hom := by
  change (p ≫ (L.functionTowerIso D m K E).hom) ≫ _ =
    (p ≫ (L.functionRecoveryIso D m E).hom) ≫ _
  rw [Category.assoc, functionTower_scheme_recovery_square, ← Category.assoc]

local instance nativeTowerFunctionTensorModule : Module E
    ((L.extendedComponentGroup D m K → K) ⊗[K] E) := by
  letI : Algebra E ((L.extendedComponentGroup D m K → K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule

section ThreeFields
variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T] [Algebra K T] [Algebra E T]
  [IsScalarTower (AlgebraicClosure κ) K T] [IsScalarTower (AlgebraicClosure κ) E T] [IsScalarTower K E T]
local instance nativeTowerFunctionTRight : Algebra T ((L.extendedComponentGroup D m K → K) ⊗[K] T) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeTowerFunctionETRight : Algebra T ((L.extendedComponentGroup D m E → E) ⊗[E] T) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeTowerFunctionIteratedTRight : Algebra T
    (((L.extendedComponentGroup D m K → K) ⊗[K] E) ⊗[E] T) := Algebra.TensorProduct.rightAlgebra

omit [IsScalarTower (AlgebraicClosure κ) K E] [IsScalarTower (AlgebraicClosure κ) K T]
  [IsScalarTower (AlgebraicClosure κ) E T] in
/-- COMPLETE three-field function coherence, with class composition. -/
theorem functionTower_coherent :
    (L.functionTowerEquiv D m E T).toAlgHom.comp
      (ComponentAffineField.coordinateMap T (L.functionTowerEquiv D m K E).toAlgHom) =
    (L.functionTowerEquiv D m K T).toAlgHom.comp
      (ComponentFieldTower.towerEquiv (k := K) (K := E) (E := T)
        (B := L.extendedComponentGroup D m K → K)).toAlgHom := by
  have he : ((L.componentClassTransition D m K E).toEquiv.trans
      (L.componentClassTransition D m E T).toEquiv) =
      (L.componentClassTransition D m K T).toEquiv := by
    apply Equiv.ext
    exact L.componentClassTransition_comp D m K E T
  have h := FunctionScalar.recovery_coherent (k := K) (K := E) (T := T)
    (L.componentClassTransition D m K E).toEquiv (L.componentClassTransition D m E T).toEquiv
  rw [he] at h
  exact h
end ThreeFields

section Identity
local instance nativeTowerFunctionIdentityRight : Algebra K
    ((L.extendedComponentGroup D m K → K) ⊗[K] K) := Algebra.TensorProduct.rightAlgebra
omit [Field E] [Algebra (AlgebraicClosure κ) E] [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Entire same-field recovery is the canonical tensor identity. -/
theorem functionTower_identity :
    L.functionTowerEquiv D m K K =
      ComponentFieldTower.identityEquiv (B := L.extendedComponentGroup D m K → K) := by
  change FunctionScalar.recovery (k := K) (K := K) (L.componentClassTransition D m K K).toEquiv = _
  rw [componentClassTransition_refl]
  exact FunctionScalar.recovery_identity
end Identity

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
omit [IsScalarTower (AlgebraicClosure κ) K E] in
/-- All function tensor coefficients retain same canonical reflection values. -/
theorem functionTower_reflection (j : ℕ) (hj : j ∈ L.residualIndices D)
    (f : L.extendedComponentGroup D m K → K) (a : E) :
    L.functionTowerEquiv D m K E (f ⊗ₜ[K] a)
      (L.extendedReflectionComponentElement D m E j hj) =
    a * algebraMap K E (f (L.extendedReflectionComponentElement D m K j hj)) := by
  rw [functionTowerEquiv_tmul,
    ← L.componentClassTransition_reflection D m K E j hj, MulEquiv.symm_apply_apply]
end Reflections

end LocalDensityMass.BasedLattice
