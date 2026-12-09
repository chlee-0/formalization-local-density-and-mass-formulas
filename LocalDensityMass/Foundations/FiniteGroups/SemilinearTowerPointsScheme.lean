import LocalDensityMass.Foundations.FiniteGroups.SemilinearTowerPoints
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTowers

/-! Compatible semilinear point composites agree on the whole
point group, with all-test tensor projections and reflection points. -/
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
local instance nativePointTowerRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativePointTowerRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativePointTowerResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativePointTowerResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance nativePointTowerKKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativePointTowerKKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativePointTowerKSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance nativePointTowerKSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance nativePointTowerKFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance nativePointTowerKFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance nativePointTowerKFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance nativePointTowerKTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance nativePointTowerKTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativePointTowerKTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance nativePointTowerKClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance nativePointTowerKClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance nativePointTowerKClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance nativePointTowerKClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance nativePointTowerKFunctionAlgebra : Algebra K (L.extendedComponentGroup D m K → K) :=
  Function.algebra (L.extendedComponentGroup D m K) K

local instance nativePointTowerKOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

local instance nativePointTowerKResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance nativePointTowerEKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativePointTowerEKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativePointTowerESourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativePointTowerESourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativePointTowerEFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativePointTowerEFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativePointTowerEFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativePointTowerETargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativePointTowerETargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativePointTowerETargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativePointTowerEClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativePointTowerEClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativePointTowerEClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativePointTowerEClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance nativePointTowerEFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance nativePointTowerEOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance nativePointTowerEResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance nativePointTowerKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance nativePointTowerKFieldModule : Module K (L.residueFieldAlgebra D m K) := by
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativePointTowerKGeoModule : Module K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := by
  letI : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule
local instance nativePointTowerIteratedFunctionRight : Algebra E
    ((L.extendedComponentGroup D m K → K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance nativePointTowerIteratedSourceRight : Algebra E
    ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

local instance pointTowerRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance pointTowerGeometricGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m

/-- Same retained groups give intermediate-field point recovery on every scheme test. -/
def intermediateTestPoints (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) ≃*
      (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E) ⟶
        L.extendedGeometricGroup D m K) :=
  SemilinearTowerPoint.intermediatePoints (k := AlgebraicClosure κ)
    (K := K) (B := L.geometricComponentRing D m) X

/-- Entire intermediate tensor projection, retaining all scheme-test points. -/
theorem intermediateTestPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.intermediateTestPoints D m K E X p).left = p.left ≫
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) :=
  SemilinearTowerPoint.intermediatePoints_left (k := AlgebraicClosure κ) (K := K) X p

/-- Scalar extension of every intermediate point retains the whole projection. -/
theorem extendedGeometricTowerPointMap_projection
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    (L.extendedGeometricTowerPointMap D m K E p).left ≫
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) =
    GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ p.left :=
  SemilinearTowerPoint.towerPointMap_projection p

/-- Full scalar-extension point coordinates, including every intermediate value. -/
theorem extendedGeometricTowerPointMap_coordinates
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K))
    (z : L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :
    ComponentAffine.fieldPointCoordinates (L.extendedGeometricTowerPointMap D m K E p)
      (L.geometricScalarInclusion D m K E z) =
    algebraMap K E (ComponentAffine.fieldPointCoordinates p z) :=
  SemilinearTowerPoint.towerPointMap_coordinates p z

/-- Same semilinear points commute with the same scalar point map. -/
theorem scalarPoints_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    L.scalarPoints D m E τ (L.extendedGeometricTowerPointMap D m K E p) =
      L.extendedGeometricTowerPointMap D m K E (L.scalarPoints D m K σ p) :=
  SemilinearTowerPoint.points_natural σ τ h
    (L.scalarSchemeIso D m K σ) (L.scalarSchemeIso D m E τ)
    (L.scalarPoints D m K σ) (L.scalarPoints D m E τ)
    (L.scalarPoints_left D m K σ) (L.scalarPoints_left D m E τ)
    (L.geometricScalarInclusion_spec D m K E σ τ h) p

/-- Inverse-scalar point compatibility follows from the same ordinary field scalar equation. -/
theorem inverseScalarPoints_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    L.scalarPoints D m E τ.symm (L.extendedGeometricTowerPointMap D m K E p) =
      L.extendedGeometricTowerPointMap D m K E (L.scalarPoints D m K σ.symm p) :=
  L.scalarPoints_tower D m K E σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h) p

/-- All source coefficients retain scalar-tower equality of the point composites. -/
theorem scalarPoints_tower_coordinates (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K))
    (z : L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :
    ComponentAffine.fieldPointCoordinates
      (L.scalarPoints D m E τ (L.extendedGeometricTowerPointMap D m K E p))
      (L.geometricScalarInclusion D m K E z) =
    algebraMap K E (σ.symm (ComponentAffine.fieldPointCoordinates p (L.scalarRingEquiv D m K σ z))) := by
  rw [scalarPoints_tower L D m K E σ τ h,
    extendedGeometricTowerPointMap_coordinates, scalarPoints_coordinates]

/-- Geometric points retain the full scalar/semilinear field-tower family law. -/
theorem scheme_scalarPoints_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E p) =
      L.extendedGeometricTowerPointMap D m K E
        (L.scalarPoints D m K σ (L.extendedGeometricPointMap D m K p)) := by
  rw [← extendedGeometricTowerPointMap_extendPoint L D m K E p]
  exact L.scalarPoints_tower D m K E σ τ h _

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same canonical A-valued reflection point retains the whole semilinear tower equality. -/
theorem scalarPoints_tower_reflection (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj))) =
    L.extendedGeometricTowerPointMap D m K E (L.scalarPoints D m K σ
      (L.extendedGeometricPointMap D m K
        (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)))) :=
by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.scheme_scalarPoints_tower D m K E σ τ h _
end Reflections
end LocalDensityMass.BasedLattice
