import LocalDensityMass.Foundations.FlatDescent.ScalarComparisonTowers
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.FunctionTowerCoordinates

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
local instance nativeComparisonRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeComparisonRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeComparisonResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeComparisonResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance nativeComparisonResidueSMul : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
local instance nativeComparisonResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance comparisonGeoGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance nativeComparisonKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeComparisonKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeComparisonSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance nativeComparisonSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance nativeComparisonFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance nativeComparisonFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance nativeComparisonFieldSMul : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
local instance nativeComparisonFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance nativeComparisonTargetCommRing : CommRing (L.componentFieldAlgebra D m K) :=
  L.componentFieldCommRing D m K
local instance nativeComparisonTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance nativeComparisonTargetSMul : SMul K (L.componentFieldAlgebra D m K) := Algebra.toSMul
local instance nativeComparisonTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativeComparisonTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance nativeComparisonClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance nativeComparisonClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance nativeComparisonClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance nativeComparisonClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance nativeComparisonOwnKGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance nativeComparisonKappaKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance nativeComparisonFunctionRight : Algebra E ((L.extendedComponentGroup D m K → K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeComparisonFunctionGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) ((L.extendedComponentGroup D m K → K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.extendedComponentGroup D m K → K) E
local instance comparisonIteratedCommRing : CommRing
    (L.componentFieldAlgebra D m K ⊗[K] E) := Algebra.TensorProduct.instCommRing
local instance comparisonIteratedRight : Algebra E ((L.componentFieldAlgebra D m K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance comparisonIteratedGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.componentFieldAlgebra D m K) E

local instance nativeComparisonFieldModule : Module K (L.residueFieldAlgebra D m K) := by
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativeComparisonGeoModule : Module K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := by
  letI : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule
local instance nativeComparisonIteratedFieldCommRing : CommRing
    (L.residueFieldAlgebra D m K ⊗[K] E) := Algebra.TensorProduct.instCommRing
local instance nativeComparisonIteratedFieldRight : Algebra E ((L.residueFieldAlgebra D m K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeComparisonIteratedGeoRight : Algebra E ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

local instance nativeComparisonDirectFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeComparisonDirectFieldRight : Algebra E (L.residueFieldAlgebra D m E) :=
  L.residueFieldAlgebraAlgebra D m E

local instance nativeComparisonLiteralFieldCommRing : CommRing
    (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.instCommRing
local instance nativeComparisonLiteralFieldRight : Algebra K
    (L.componentResidueRing D m ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
local instance nativeComparisonLiteralFieldSMul : SMul K
    (L.componentResidueRing D m ⊗[κ] K) := Algebra.toSMul
local instance nativeComparisonLiteralFieldModule : Module K
    (L.componentResidueRing D m ⊗[κ] K) := Algebra.toModule
local instance nativeComparisonLiteralIteratedFieldRight : Algebra E
    ((L.componentResidueRing D m ⊗[κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

/-- Same geometric coordinate cancellation for the field tower. -/
def geometricTowerEquiv :
    (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E ≃ₐ[E]
      L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E :=
  ComponentFieldTower.towerEquiv (k := AlgebraicClosure κ) (K := K)

local instance comparisonIteratedFieldRight :
    letI : Algebra κ K := nativeCoordinateKappaAlgebra (κ := κ) K
    letI : CommRing (L.residueFieldAlgebra D m K) := L.nativeCoordinateFieldResidueRing D m K
    letI : Algebra K (L.residueFieldAlgebra D m K) := L.nativeCoordinateFieldResidueRight D m K
    Algebra E (L.residueFieldAlgebra D m K ⊗[K] E) := by
  letI : Algebra κ K := nativeCoordinateKappaAlgebra (κ := κ) K
  letI : CommRing (L.residueFieldAlgebra D m K) := L.nativeCoordinateFieldResidueRing D m K
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.nativeCoordinateFieldResidueRight D m K
  exact Algebra.TensorProduct.rightAlgebra

/-- Entire residue recovery commutes with scalar cancellation. -/
theorem residueRecovery_tower :
    (L.geometricTowerEquiv D m K E).toAlgHom.comp
      (A := L.residueFieldAlgebra D m K ⊗[K] E)
      (ComponentAffineField.coordinateMap E (L.residueRecovery D m K).toAlgHom) =
    (L.residueRecovery D m E).toAlgHom.comp
      (L.residueFieldTowerEquiv D m K E).toAlgHom :=
  ScalarComparison.rightExtend_tower (L.residueTensorEquiv D m)

/-- Pi comparison commutes on the entire algebra with class transitions. -/
theorem functionCoordinateMap_tower :
    (L.geometricTowerEquiv D m K E).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (L.functionCoordinateMap D m K)) =
    (L.functionCoordinateMap D m E).comp
      (L.functionTowerEquiv D m K E).toAlgHom := by
  have h : ((L.geometricTowerEquiv D m K E).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (L.functionCoordinateMap D m K))).comp
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom) =
    ((L.functionCoordinateMap D m E).comp
      (L.functionTowerEquiv D m K E).toAlgHom).comp
      (ComponentAffineField.coordinateMap E (L.componentRecovery D m K).toAlgHom) := by
    rw [AlgHom.comp_assoc, ← ScalarComparison.coordinateMap_comp,
      functionCoordinateMap_square_hom, ScalarComparison.coordinateMap_comp]
    change ((L.geometricTowerEquiv D m K E).toAlgHom.comp
      (A := L.residueFieldAlgebra D m K ⊗[K] E)
      (ComponentAffineField.coordinateMap E (L.residueRecovery D m K).toAlgHom)).comp
        (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K)) = _
    rw [L.residueRecovery_tower D m K E]
    change (L.residueRecovery D m E).toAlgHom.comp
      (A := L.componentFieldAlgebra D m K ⊗[K] E)
      ((L.residueFieldTowerEquiv D m K E).toAlgHom.comp
        (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K))) = _
    rw [L.fieldComponentTower_square D m K E]
    change ((L.residueRecovery D m E).toAlgHom.comp
      (L.fieldComponentCoordinateMap D m E)).comp
        (L.componentFieldTowerEquiv D m K E).toAlgHom = _
    rw [← L.functionCoordinateMap_square_hom D m E, AlgHom.comp_assoc,
      ← L.functionTower_recovery_square D m K E, ← AlgHom.comp_assoc]
  apply AlgHom.ext
  intro z
  obtain ⟨w, hw⟩ := (FunctionScalar.extendEquiv (K := E)
    (L.componentRecovery D m K)).surjective z
  change (FunctionScalar.extendEquiv (K := E) (L.componentRecovery D m K)).toAlgHom w = z at hw
  rw [FunctionScalar.extendEquiv_hom] at hw
  rw [← hw]
  exact congrArg (fun f => f w) h

local instance nativeComparisonIteratedGeoGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) E

/-- The same canonical source Spec tower, retaining direct/iterated groups. -/
def geometricTowerIso : L.extendedGeometricGroup D m E ≅
    AffineEtaleReduction.affine (A := E) ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) :=
  ComponentAffine.algebraIso (L.geometricTowerEquiv D m K E)

theorem geometricTowerIso_isMonHom : IsMonHom (L.geometricTowerIso D m K E).hom :=
  ComponentFieldGroup.towerIso_isMonHom

theorem geometricTowerIso_inv_isMonHom : IsMonHom (L.geometricTowerIso D m K E).inv := by
  letI := L.geometricTowerIso_isMonHom D m K E
  infer_instance

/-- Entire Pi comparison scheme tower square. -/
theorem functionGroupMap_tower :
    L.functionGroupMap D m E ≫ (L.functionTowerIso D m K E).hom =
    (L.geometricTowerIso D m K E).hom ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E
        (L.functionCoordinateMap D m K)) := by
  exact (FunctionScalar.schemeSquare (k := E)
    (ComponentAffineField.coordinateMap E (L.functionCoordinateMap D m K))
    (L.geometricTowerEquiv D m K E).toAlgHom
    (L.functionTowerEquiv D m K E).toAlgHom
    (L.functionCoordinateMap D m E)
    (L.functionCoordinateMap_tower D m K E)).symm

/-- Hom/inverse structure projections on the same source tower. -/
theorem geometricTowerIso_projection :
    (L.geometricTowerIso D m K E).hom.left ≫
      (AffineEtaleReduction.affine (A := E) ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E)).hom =
    (L.extendedGeometricGroup D m E).hom :=
  (L.geometricTowerIso D m K E).hom.w

theorem geometricTowerIso_inv_projection :
    (L.geometricTowerIso D m K E).inv.left ≫ (L.extendedGeometricGroup D m E).hom =
    (AffineEtaleReduction.affine (A := E) ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E)).hom :=
  (L.geometricTowerIso D m K E).inv.w

/-- Every scheme test has the canonical group point equivalence. -/
def geometricTowerPoints (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E)) := by
  letI := L.geometricTowerIso_isMonHom D m K E
  exact ScalarFiber.postIsoPoints (L.geometricTowerIso D m K E) X

/-- All-test Pi points retain the entire comparison tower square. -/
theorem geometricTowerPoints_square (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.functionTowerPoints D m K E X (p ≫ L.functionGroupMap D m E) =
    L.geometricTowerPoints D m K E X p ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E
        (L.functionCoordinateMap D m K)) := by
  change (p ≫ L.functionGroupMap D m E) ≫ _ = (p ≫ (L.geometricTowerIso D m K E).hom) ≫ _
  rw [Category.assoc, functionGroupMap_tower, ← Category.assoc]

end LocalDensityMass.BasedLattice
