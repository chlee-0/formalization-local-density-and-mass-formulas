import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerGroup
import LocalDensityMass.Geometry.Components.RationalDescent.LinearAlgebraComponentFieldTowerCoordinates

/-! Same canonical source/component identity and tower isomorphisms are group morphisms for the RETAINED direct and iterated tensorGroup structures.
All-test point groups reflect laws. No group/operation/model certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance fieldGroupGroupResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance fieldGroupComponentGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m
local instance fieldGroupResidueGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance fieldGroupTargetObjectGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m
section Tower
variable (K E : Type u) [Field K] [Field E] [Algebra κ K] [Algebra κ E]
  [Algebra K E] [IsScalarTower κ K E]
local instance fieldGroupMiddleComponentRing : CommRing (L.componentFieldAlgebra D m K) := L.componentFieldCommRing D m K
local instance fieldGroupMiddleResidueRing : CommRing (L.residueFieldAlgebra D m K) := L.residueFieldCommRing D m K
local instance fieldGroupMiddleComponentAlgebra : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance fieldGroupMiddleResidueAlgebra : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance fieldGroupMiddleResidueSMul : SMul K (L.residueFieldAlgebra D m K) := Algebra.toSMul
local instance fieldGroupMiddleResidueModule : Module K (L.residueFieldAlgebra D m K) := Algebra.toModule
local instance fieldGroupDirectComponentRing : CommRing (L.componentFieldAlgebra D m E) := L.componentFieldCommRing D m E
local instance fieldGroupDirectResidueRing : CommRing (L.residueFieldAlgebra D m E) := L.residueFieldCommRing D m E
local instance fieldGroupDirectComponentAlgebra : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance fieldGroupDirectResidueAlgebra : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance fieldGroupMiddleComponentGroup : GrpObj (L.fieldComponentObject D m K) := L.componentFieldGroup D m K
local instance fieldGroupMiddleResidueGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance fieldGroupDirectComponentGroup : GrpObj (L.fieldComponentObject D m E) := L.componentFieldGroup D m E
local instance fieldGroupDirectResidueGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance fieldGroupIteratedComponentAlgebra : Algebra E ((L.componentFieldAlgebra D m K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldGroupIteratedResidueRing : CommRing ((L.residueFieldAlgebra D m K) ⊗[K] E) := Algebra.TensorProduct.instCommRing
local instance fieldGroupIteratedResidueAlgebra : Algebra E ((L.residueFieldAlgebra D m K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldGroupIteratedComponentGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.componentFieldAlgebra D m K) E
local instance fieldGroupIteratedResidueGroup : GrpObj (AffineEtaleReduction.affine (A := E) ((L.residueFieldAlgebra D m K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.residueFieldAlgebra D m K) E

/-- Canonical same target tower iso respects RETAINED direct/iterated group laws. -/
theorem componentFieldTowerIso_isMonHom :
    IsMonHom (L.componentFieldTowerIso D m K E).hom :=
  ComponentFieldGroup.towerIso_isMonHom (k := κ) (K := K) (E := E) (B := L.invariantComponentAlgebra D m)

/-- Canonical same residue tower iso respects its group laws. -/
theorem residueFieldTowerIso_isMonHom :
    IsMonHom (L.residueFieldTowerIso D m K E).hom :=
  ComponentFieldGroup.towerIso_isMonHom (k := κ) (K := K) (E := E) (B := L.componentResidueRing D m)

theorem componentFieldTowerIso_inv_isMonHom : IsMonHom (L.componentFieldTowerIso D m K E).inv := by
  letI := L.componentFieldTowerIso_isMonHom D m K E
  infer_instance

theorem residueFieldTowerIso_inv_isMonHom : IsMonHom (L.residueFieldTowerIso D m K E).inv := by
  letI := L.residueFieldTowerIso_isMonHom D m K E
  infer_instance

omit [Algebra κ E] [IsScalarTower κ K E] in
/-- Same iterated comparison is a group morphism, retaining all coordinates. -/
theorem iteratedFieldComponentMap_isMonHom :
    IsMonHom (AffineEtaleReduction.affineMap (A := E)
      (T := (L.componentFieldAlgebra D m K) ⊗[K] E)
      (U := (L.residueFieldAlgebra D m K) ⊗[K] E)
      (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K))) := by
  letI : IsMonHom (AffineEtaleReduction.affineMap (L.fieldComponentCoordinateMap D m K)) :=
    L.fieldComponentMap_isMonHom D m K
  exact ComponentAffineField.coordinateMap_isMonHom E (L.fieldComponentCoordinateMap D m K)

/-- True all-scheme point MulEquiv induced by the same canonical target iso. -/
def componentFieldTowerPointMulEquiv (X : Over (Spec (.of E))) :
    (X ⟶ L.fieldComponentObject D m E) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E)) := by
  letI := L.componentFieldTowerIso_isMonHom D m K E
  exact ScalarFiber.postIsoPoints (L.componentFieldTowerIso D m K E) X

/-- True all-scheme residue point MulEquiv, with the retained iterated group. -/
def residueFieldTowerPointMulEquiv (X : Over (Spec (.of E))) :
    (X ⟶ L.fieldResidueObject D m E) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) ((L.residueFieldAlgebra D m K) ⊗[K] E)) := by
  letI := L.residueFieldTowerIso_isMonHom D m K E
  exact ScalarFiber.postIsoPoints (L.residueFieldTowerIso D m K E) X
/-- All source-test group points commute with same whole tower square. -/
theorem fieldComponentTowerPoint_square (X : Over (Spec (.of E)))
    (p : X ⟶ L.fieldResidueObject D m E) :
    L.componentFieldTowerPointMulEquiv D m K E X (p ≫ L.fieldComponentMap D m E) =
      L.residueFieldTowerPointMulEquiv D m K E X p ≫
        AffineEtaleReduction.affineMap (A := E)
          (T := (L.componentFieldAlgebra D m K) ⊗[K] E)
          (U := (L.residueFieldAlgebra D m K) ⊗[K] E)
          (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K)) := by
  change (p ≫ L.fieldComponentMap D m E) ≫ (L.componentFieldTowerIso D m K E).hom =
    (p ≫ (L.residueFieldTowerIso D m K E).hom) ≫ _
  rw [Category.assoc, L.fieldComponentTower_scheme_square D m K E, ← Category.assoc]

end Tower

section Identity
local instance fieldGroupIdentityComponentRing : CommRing (L.componentFieldAlgebra D m κ) := L.componentFieldCommRing D m κ
local instance fieldGroupIdentityResidueRing : CommRing (L.residueFieldAlgebra D m κ) := L.residueFieldCommRing D m κ
local instance fieldGroupIdentityComponentAlgebra : Algebra κ (L.componentFieldAlgebra D m κ) := L.componentFieldAlgebraAlgebra D m κ
local instance fieldGroupIdentityResidueAlgebra : Algebra κ (L.residueFieldAlgebra D m κ) := L.residueFieldAlgebraAlgebra D m κ
local instance fieldGroupIdentityComponentGroup : GrpObj (L.fieldComponentObject D m κ) := L.componentFieldGroup D m κ
local instance fieldGroupIdentityResidueGroup : GrpObj (L.fieldResidueObject D m κ) := L.residueFieldGroup D m κ

theorem componentFieldIdentityIso_isMonHom : IsMonHom (L.componentFieldIdentityIso D m).hom :=
  ComponentFieldGroup.identityIso_isMonHom (k := κ) (B := L.invariantComponentAlgebra D m)

theorem residueFieldIdentityIso_isMonHom : IsMonHom (L.residueFieldIdentityIso D m).hom :=
  ComponentFieldGroup.identityIso_isMonHom (k := κ) (B := L.componentResidueRing D m)

theorem componentFieldIdentityIso_inv_isMonHom : IsMonHom (L.componentFieldIdentityIso D m).inv := by
  letI := L.componentFieldIdentityIso_isMonHom D m
  infer_instance

theorem residueFieldIdentityIso_inv_isMonHom : IsMonHom (L.residueFieldIdentityIso D m).inv := by
  letI := L.residueFieldIdentityIso_isMonHom D m
  infer_instance
/-- Canonical identity field target induces a true ALL-scheme point MulEquiv. -/
def componentFieldIdentityPointMulEquiv (X : Over (Spec (.of κ))) :
    (X ⟶ L.componentTargetObject D m) ≃* (X ⟶ L.fieldComponentObject D m κ) := by
  letI := L.componentFieldIdentityIso_isMonHom D m
  exact ScalarFiber.postIsoPoints (L.componentFieldIdentityIso D m) X

/-- Canonical identity source induces a true all-scheme residue point MulEquiv. -/
def residueFieldIdentityPointMulEquiv (X : Over (Spec (.of κ))) :
    (X ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) ≃*
      (X ⟶ L.fieldResidueObject D m κ) := by
  letI := L.residueFieldIdentityIso_isMonHom D m
  exact ScalarFiber.postIsoPoints (L.residueFieldIdentityIso D m) X

/-- Every group test has same identity-field comparison value. -/
theorem fieldComponentIdentityPoint_square (X : Over (Spec (.of κ)))
    (p : X ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :
    L.componentFieldIdentityPointMulEquiv D m X (p ≫ L.residueComponentGroupMap D m) =
      L.residueFieldIdentityPointMulEquiv D m X p ≫ L.fieldComponentMap D m κ := by
  change (p ≫ L.residueComponentGroupMap D m) ≫ (L.componentFieldIdentityIso D m).hom =
    (p ≫ (L.residueFieldIdentityIso D m).hom) ≫ _
  have h := congrArg (fun f => p ≫ f) (L.fieldComponentIdentity_scheme_square D m)
  simp only [Category.assoc] at h ⊢
  exact h
end Identity
end LocalDensityMass.BasedLattice
