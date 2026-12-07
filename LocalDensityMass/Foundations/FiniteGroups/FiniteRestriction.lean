import LocalDensityMass.Foundations.Representations.ClosureSemilinearAction

/-! Normal-field restriction constructs every closure-compatible pair.
Same point/class action and finite Galois factor retained. -/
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
local instance nativeRestrictionRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeRestrictionRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeRestrictionResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeRestrictionResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativeRestrictionKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeRestrictionKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeRestrictionSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeRestrictionSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeRestrictionFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeRestrictionFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeRestrictionFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativeRestrictionFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativeRestrictionResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m


local instance restrictionGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance nativeRestrictionOldRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

local instance restrictionClassGroup : Group (L.extendedComponentGroup D m E) :=
  L.extendedComponentGroupStructure D m E
local instance schemeRestrictionClassGroup : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m



/-- Restriction to same normal algebraic closure, for every further E. -/
def closureRestriction : (E ≃ₐ[κ] E) →*
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :=
  AlgEquiv.restrictNormalHom (AlgebraicClosure κ)

omit [CharP κ 2] in
/-- All old closure coefficients satisfy the field compatibility equation. -/
theorem closureRestriction_compatibility (τ : E ≃ₐ[κ] E) (x : AlgebraicClosure κ) :
    τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E
      (closureRestriction (κ := κ) E τ x) :=
  (AlgEquiv.restrictNormal_commutes τ (AlgebraicClosure κ) x).symm

/-- Whole point map is identified with the closure action for every τ. -/
theorem scalarPoints_restriction (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E p) =
      L.extendedGeometricPointMap D m E
        (L.scalarPointMulEquiv D m (closureRestriction (κ := κ) E τ) p) :=
  L.scalarPoints_oldClosure D m E _ τ (closureRestriction_compatibility E τ) p

/-- Left point action uses the same restricted inverse closure scalar. -/
theorem galoisPointAction_restriction (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI := L.galoisPointAction D m E
    τ • L.extendedGeometricPointMap D m E p =
      L.extendedGeometricPointMap D m E
        (L.scalarPointMulEquiv D m (closureRestriction (κ := κ) E τ).symm p) :=
  L.galoisPointAction_oldClosure D m E _ τ (closureRestriction_compatibility E τ) p

/-- Every class action is the closure action through the same true MulEquiv. -/
theorem galoisComponentAction_restriction (τ : E ≃ₐ[κ] E)
    (c : L.geometricComponentGroup D m) :
    letI := L.schemeGaloisComponentAction D m E
    letI := L.galoisComponentAction D m
    τ • L.componentFieldClassMulEquiv D m E c =
      L.componentFieldClassMulEquiv D m E (closureRestriction (κ := κ) E τ • c) :=
  L.galoisComponentAction_oldClosure D m E _ τ (closureRestriction_compatibility E τ) c

/-- Same finite-field restriction, constructed from closure and finite restrictions. -/
def finiteRestriction : (E ≃ₐ[κ] E) →*
    (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :=
  (L.componentScalarRestriction D m).comp (closureRestriction (κ := κ) E)

/-- Every finite-field coefficient has its E-automorphism value. -/
theorem finiteRestriction_coefficients (τ : E ≃ₐ[κ] E) (x : L.componentNormalField D m) :
    algebraMap (AlgebraicClosure κ) E (L.finiteRestriction D m E τ x : AlgebraicClosure κ) =
      τ (algebraMap (AlgebraicClosure κ) E (x : AlgebraicClosure κ)) := by
  letI := L.componentNormalField_normal D m
  change algebraMap (AlgebraicClosure κ) E
    (AlgEquiv.restrictNormalHom (L.componentNormalField D m)
      (closureRestriction (κ := κ) E τ) x : AlgebraicClosure κ) = _
  rw [AlgEquiv.restrictNormalHom_apply]
  exact (closureRestriction_compatibility E τ x).symm

/-- The finite restriction is trivial exactly when every finite-field coefficient is fixed. -/
theorem finiteRestriction_eq_one_iff (τ : E ≃ₐ[κ] E) :
    L.finiteRestriction D m E τ = 1 ↔
      ∀ x : L.componentNormalField D m,
        τ (algebraMap (AlgebraicClosure κ) E (x : AlgebraicClosure κ)) =
          algebraMap (AlgebraicClosure κ) E (x : AlgebraicClosure κ) := by
  constructor
  · intro h x
    have hx := L.finiteRestriction_coefficients D m E τ x
    rw [h] at hx
    exact hx.symm
  · intro h
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    apply (algebraMap (AlgebraicClosure κ) E).injective
    rw [finiteRestriction_coefficients, h]
    rfl

/-- Every class value factors through same finite normal field. -/
theorem finiteGaloisComponentRepresentation_factor (τ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    letI := L.schemeGaloisComponentAction D m E
    L.schemeFiniteGaloisComponentRepresentation D m E
      (L.finiteRestriction D m E τ) c = τ • c :=
  L.scheme_finiteGaloisComponentRepresentation_restrict D m E _ τ
    (closureRestriction_compatibility E τ) c

/-- Representation of the RETAINED class action. -/
def schemeGaloisComponentRepresentation : (E ≃ₐ[κ] E) →* MulAut (L.extendedComponentGroup D m E) := by
  letI := L.schemeGaloisComponentAction D m E
  exact MulDistribMulAction.toMulAut _ _

/-- Entire representation equals the same finite representation after restriction. -/
theorem galoisComponentRepresentation_factor :
    L.schemeGaloisComponentRepresentation D m E =
      (L.schemeFiniteGaloisComponentRepresentation D m E).comp (L.finiteRestriction D m E) := by
  apply MonoidHom.ext
  intro τ
  apply MulEquiv.ext
  intro c
  exact (L.finiteGaloisComponentRepresentation_factor D m E τ c).symm

/-- All Pi coefficients keep restricted closure labels. -/
theorem galoisPointAction_restriction_pi (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisPointAction D m E
    letI := L.galoisComponentAction D m
    ComponentAffine.fieldPointCoordinates (τ • L.extendedGeometricPointMap D m E p)
      (L.functionCoordinateMap D m E f) =
    f (L.componentFieldClassMulEquiv D m E
      (closureRestriction (κ := κ) E τ • L.componentProjection D m p)) :=
  L.galoisPointAction_oldClosure_pi D m E _ τ
    (closureRestriction_compatibility E τ) p f

end LocalDensityMass.BasedLattice
