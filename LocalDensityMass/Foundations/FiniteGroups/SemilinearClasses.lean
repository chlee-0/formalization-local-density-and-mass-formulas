import LocalDensityMass.Geometry.Components.RationalDescent.TensorScalarComponentGroups
import LocalDensityMass.Foundations.GroupSchemes.FunctionGroupRecovery

/-! Kappa-semilinear points and their congruence quotient
groups, with the whole scheme automorphism derived through recovery. -/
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
local instance nativeSemilinearRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeSemilinearRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeSemilinearResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeSemilinearResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance nativeSemilinearResidueSMul : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
local instance nativeSemilinearResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativeSemilinearKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeSemilinearKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeSemilinearSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeSemilinearSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeSemilinearFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeSemilinearFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeSemilinearFieldSMul : SMul E (L.residueFieldAlgebra D m E) := Algebra.toSMul
local instance nativeSemilinearFieldModule : Module E (L.residueFieldAlgebra D m E) := Algebra.toModule
local instance nativeSemilinearFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativeSemilinearTargetCommRing : CommRing (L.componentFieldAlgebra D m E) :=
  L.componentFieldCommRing D m E
local instance nativeSemilinearTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativeSemilinearTargetSMul : SMul E (L.componentFieldAlgebra D m E) := Algebra.toSMul
local instance nativeSemilinearTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativeSemilinearTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativeSemilinearClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativeSemilinearClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativeSemilinearClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativeSemilinearClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance nativeSemilinearOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance nativeSemilinearResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance nativeSemilinearTensorCommRing : CommRing (L.componentResidueRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.instCommRing
local instance nativeSemilinearTensorRight : Algebra E (L.componentResidueRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeSemilinearTensorGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.componentResidueRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.componentResidueRing D m) E

/-- Scalar scheme iso, through same residue recovery. -/
def scalarSchemeIso (τ : E ≃ₐ[κ] E) :
    (L.extendedGeometricGroup D m E).left ≅ (L.extendedGeometricGroup D m E).left :=
  ((Over.forget _).mapIso (L.residueRecoveryIso D m E)).trans
    ((TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).trans
      ((Over.forget _).mapIso (L.residueRecoveryIso D m E).symm))

/-- Semilinear point MulEquiv retains the group. -/
def scalarPoints (τ : E ≃ₐ[κ] E) :
    ComponentPointGroup.Points (L.extendedGeometricGroup D m E) ≃*
      ComponentPointGroup.Points (L.extendedGeometricGroup D m E) :=
  (L.residueRecoveryPoints D m E _).trans
    ((TensorScalarComponent.points (L.componentResidueRing D m) τ).trans
      (L.residueRecoveryPoints D m E _).symm)

/-- Entire semilinear point law, including the inverse field projection. -/
theorem scalarPoints_left (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    (L.scalarPoints D m E τ p).left = (TensorScalarComponent.fieldIso τ).inv ≫
      p.left ≫ (L.scalarSchemeIso D m E τ).hom := by
  change (TensorScalarComponent.points (L.componentResidueRing D m) τ
      (p ≫ (L.residueRecoveryIso D m E).hom)).left ≫
      (L.residueRecoveryIso D m E).inv.left = _
  have h := TensorScalarComponent.points_left (k := κ) (E := E)
    (L.componentResidueRing D m) τ (p ≫ (L.residueRecoveryIso D m E).hom)
  have hpost := congrArg (fun q => q ≫ (L.residueRecoveryIso D m E).inv.left) h
  have assoc {X Y Z : Scheme.{u}} (v : X ⟶ X) (q : X ⟶ Y) (i : Y ⟶ Z)
      (t : Z ⟶ Z) (j : Z ⟶ Y) :
      (v ≫ (q ≫ i) ≫ t) ≫ j = v ≫ q ≫ i ≫ t ≫ j := by
    simp only [Category.assoc]
  exact hpost.trans (assoc (TensorScalarComponent.fieldIso τ).inv p.left
    (L.residueRecoveryIso D m E).hom.left
    (TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom
    (L.residueRecoveryIso D m E).inv.left)

/-- Point hom descends through its congruence/group law. -/
def scalarClassMulEquiv (τ : E ≃ₐ[κ] E) :
    L.extendedComponentGroup D m E ≃* L.extendedComponentGroup D m E :=
  PointSemilinear.groupEquiv (L.extendedGeometricGroup D m E)
    (TensorScalarComponent.fieldIso τ) (L.scalarSchemeIso D m E τ)
    (L.scalarPoints D m E τ) (L.scalarPoints_left D m E τ)

/-- All point classes retain the semilinear point map. -/
theorem scalarClassMulEquiv_projection (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.scalarClassMulEquiv D m E τ (ComponentPointGroup.projection _ p) =
      ComponentPointGroup.projection _ (L.scalarPoints D m E τ p) := rfl

/-- Entire topological class diagram, with no coverage certificate. -/
theorem scalarClassMulEquiv_classes (τ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    ComponentPointGroup.classes _ (L.scalarClassMulEquiv D m E τ c) =
      schemeComponentEquiv (L.scalarSchemeIso D m E τ) (ComponentPointGroup.classes _ c) :=
  PointSemilinear.groupMap_classes (L.extendedGeometricGroup D m E)
    (TensorScalarComponent.fieldIso τ) (L.scalarSchemeIso D m E τ)
    (L.scalarPoints D m E τ) (L.scalarPoints_left D m E τ) c

end LocalDensityMass.BasedLattice
