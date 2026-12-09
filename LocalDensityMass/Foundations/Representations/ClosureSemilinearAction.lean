import LocalDensityMass.Foundations.FiniteGroups.IntegralSemilinearPoints
import LocalDensityMass.Foundations.Representations.SemilinearPointAction

/-! Whole semilinear points agree with the old-closure action.
Compatible field scalars give class equivariance and finite restriction. -/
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
local instance closureActionRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance closureActionRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance closureActionResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance closureActionResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance closureActionKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance closureActionKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance closureActionSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance closureActionSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance closureActionFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance closureActionFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance closureActionFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance closureActionFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance closureActionResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m


local instance closureActionGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance closureActionOldRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

local instance closureActionClassGroup : Group (L.extendedComponentGroup D m E) :=
  L.extendedComponentGroupStructure D m E
local instance initialClosureActionClassGroup : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m


/-- Every old geometric point retains all residue and field coefficients under same recovery. -/
theorem extendedOldPoint_recovery
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (b : κ) (r : (L.geometricDilatationStage D m).carrier) (a : E) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ComponentAffine.fieldPointCoordinates (L.extendedGeometricPointMap D m E p)
      (L.residueRecovery D m E ((b ⊗ₜ[A] r) ⊗ₜ[κ] a)) =
    algebraMap (AlgebraicClosure κ) E
      (algebraMap κ (AlgebraicClosure κ) b * L.geometricPointCoordinates D m p r) * a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  rw [residueRecovery_tmul, residueTensorEquiv_tmul, mul_one]
  let q := p ≫ (L.geometricComponentRingGroupIso D m).hom
  have he (z : L.geometricComponentRing D m) :
      ComponentAffine.fieldPointCoordinates (L.extendedGeometricPointMap D m E p)
        (z ⊗ₜ[AlgebraicClosure κ] a) =
      algebraMap (AlgebraicClosure κ) E (ComponentAffine.fieldPointCoordinates q z) * a := by
    have hz : z ⊗ₜ[AlgebraicClosure κ] a = (z ⊗ₜ[AlgebraicClosure κ] 1) * (1 ⊗ₜ[AlgebraicClosure κ] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hz, map_mul]
    change ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := E) q)
      (z ⊗ₜ[AlgebraicClosure κ] 1) *
      ComponentAffine.fieldPointCoordinates (ComponentClassField.extendPoint (K := E) q)
        (1 ⊗ₜ[AlgebraicClosure κ] a) = _
    rw [IntegralSemilinearPoint.extend_coordinates]
    change _ * ComponentAffine.fieldPointCoordinates _ (algebraMap E _ a) = _
    rw [AlgHom.commutes]
    rfl
  rw [he]
  change algebraMap (AlgebraicClosure κ) E
    (L.geometricTensorPointCoordinates D m p (r ⊗ₜ[A] algebraMap κ (AlgebraicClosure κ) b)) * a = _
  rw [geometricTensorPointCoordinates_tmul,
    mul_comm (L.geometricPointCoordinates D m p r) (algebraMap κ (AlgebraicClosure κ) b)]

/-- Whole scalar point equals extension of the closure scalar point. -/
theorem scalarPoints_oldClosure
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E p) =
      L.extendedGeometricPointMap D m E (L.scalarPointMulEquiv D m σ p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let P := L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E p)
  let Q := L.extendedGeometricPointMap D m E (L.scalarPointMulEquiv D m σ p)
  let f : L.residueFieldAlgebra D m E →+* E :=
    (ComponentAffine.fieldPointCoordinates P).toRingHom.comp
      (L.residueRecovery D m E).toRingHom
  let g : L.residueFieldAlgebra D m E →+* E :=
    (ComponentAffine.fieldPointCoordinates Q).toRingHom.comp
      (L.residueRecovery D m E).toRingHom
  apply SemilinearPointFamily.points_ext
  intro z
  obtain ⟨w, rfl⟩ := (L.residueRecovery D m E).surjective z
  change f w = g w
  induction w using TensorProduct.induction_on with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | add x y hx hy =>
    exact (f.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (g.map_add x y).symm)
  | tmul s a =>
    induction s using TensorProduct.induction_on with
    | zero => simpa only [TensorProduct.zero_tmul] using f.map_zero.trans g.map_zero.symm
    | add x y hx hy =>
      simpa only [TensorProduct.add_tmul] using
        (f.map_add (x ⊗ₜ[κ] a) (y ⊗ₜ[κ] a)).trans
          ((congrArg₂ (· + ·) hx hy).trans (g.map_add (x ⊗ₜ[κ] a) (y ⊗ₜ[κ] a)).symm)
    | tmul b r =>
      change ComponentAffine.fieldPointCoordinates
        (L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E p))
        (L.residueRecovery D m E ((b ⊗ₜ[A] r) ⊗ₜ[κ] a)) =
          ComponentAffine.fieldPointCoordinates
            (L.extendedGeometricPointMap D m E (L.scalarPointMulEquiv D m σ p))
            (L.residueRecovery D m E ((b ⊗ₜ[A] r) ⊗ₜ[κ] a))
      rw [scalarPoints_coordinates, scalarRingEquiv_recovery]
      rw [extendedOldPoint_recovery, extendedOldPoint_recovery, map_mul,
        AlgEquiv.symm_apply_apply, SemilinearTower.inverse_compatible σ τ h,
        scalarPointMulEquiv_coordinates]
      change algebraMap (AlgebraicClosure κ) E
        (σ.symm (algebraMap κ (AlgebraicClosure κ) b * L.geometricPointCoordinates D m p r)) * a =
        algebraMap (AlgebraicClosure κ) E
          (algebraMap κ (AlgebraicClosure κ) b * σ.symm (L.geometricPointCoordinates D m p r)) * a
      rw [map_mul, σ.symm.commutes]

/-- The congruence intertwines the same closure class MulEquiv. -/
theorem scalarClassMulEquiv_oldClosure
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (c : L.geometricComponentGroup D m) :
    L.scalarClassMulEquiv D m E τ (L.componentFieldClassMulEquiv D m E c) =
      L.componentFieldClassMulEquiv D m E (L.scalarComponentMulEquiv D m σ c) := by
  refine Quotient.inductionOn c ?_
  intro p
  change L.scalarClassMulEquiv D m E τ
    (ComponentPointGroup.projection _ (L.extendedGeometricPointMap D m E p)) = _
  rw [scalarClassMulEquiv_projection, L.scalarPoints_oldClosure D m E σ τ h]
  rw [← componentFieldClassMulEquiv_projection, ← scalarPointMulEquiv_projection]
  rfl

/-- Left point action is the inverse-scalar point map after extension. -/
theorem galoisPointAction_oldClosure
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m)) :
    letI := L.galoisPointAction D m E
    τ • L.extendedGeometricPointMap D m E p =
      L.extendedGeometricPointMap D m E (L.scalarPointMulEquiv D m σ.symm p) :=
  L.scalarPoints_oldClosure D m E σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h) p

/-- Same true class MulEquiv identifies and left Galois actions. -/
theorem galoisComponentAction_oldClosure
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (c : L.geometricComponentGroup D m) :
    letI := L.schemeGaloisComponentAction D m E
    letI := L.galoisComponentAction D m
    τ • L.componentFieldClassMulEquiv D m E c =
      L.componentFieldClassMulEquiv D m E (σ • c) :=
  L.scalarClassMulEquiv_oldClosure D m E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h) c

/-- Every Pi function keeps its same closure-action label on points. -/
theorem galoisPointAction_oldClosure_pi
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (p : ComponentPointGroup.Points (L.geometricModelGroup D m))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisPointAction D m E
    letI := L.galoisComponentAction D m
    ComponentAffine.fieldPointCoordinates (τ • L.extendedGeometricPointMap D m E p)
      (L.functionCoordinateMap D m E f) =
    f (L.componentFieldClassMulEquiv D m E (σ • L.componentProjection D m p)) := by
  letI := L.galoisPointAction D m E
  letI := L.schemeGaloisComponentAction D m E
  letI := L.galoisComponentAction D m
  rw [galoisPointAction_pi]
  change f (τ • L.componentFieldClassMulEquiv D m E (L.componentProjection D m p)) = _
  rw [L.galoisComponentAction_oldClosure D m E σ τ h]

/-- Finite representation acts on the group through the class MulEquiv. -/
def schemeFiniteGaloisComponentRepresentation :
    (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) →*
      MulAut (L.extendedComponentGroup D m E) where
  toFun γ := (L.componentFieldClassMulEquiv D m E).symm.trans
    ((L.finiteGaloisComponentRepresentation D m γ).trans (L.componentFieldClassMulEquiv D m E))
  map_one' := by
    apply MulEquiv.ext
    intro c
    change L.componentFieldClassMulEquiv D m E
      ((L.finiteGaloisComponentRepresentation D m 1) ((L.componentFieldClassMulEquiv D m E).symm c)) = c
    rw [map_one]
    exact (L.componentFieldClassMulEquiv D m E).apply_symm_apply c
  map_mul' γ δ := by
    apply MulEquiv.ext
    intro c
    change L.componentFieldClassMulEquiv D m E
      ((L.finiteGaloisComponentRepresentation D m (γ * δ)) ((L.componentFieldClassMulEquiv D m E).symm c)) =
      L.componentFieldClassMulEquiv D m E
        ((L.finiteGaloisComponentRepresentation D m γ)
          ((L.componentFieldClassMulEquiv D m E).symm
            (L.componentFieldClassMulEquiv D m E
              ((L.finiteGaloisComponentRepresentation D m δ) ((L.componentFieldClassMulEquiv D m E).symm c)))))
    rw [map_mul, MulEquiv.symm_apply_apply]
    rfl

/-- All class labels retain the same finite Galois representation. -/
theorem finiteGaloisComponentRepresentation_apply_fieldClass
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (c : L.geometricComponentGroup D m) :
    L.schemeFiniteGaloisComponentRepresentation D m E γ (L.componentFieldClassMulEquiv D m E c) =
      L.componentFieldClassMulEquiv D m E (L.finiteGaloisComponentRepresentation D m γ c) := by
  change L.componentFieldClassMulEquiv D m E
    ((L.finiteGaloisComponentRepresentation D m γ)
      ((L.componentFieldClassMulEquiv D m E).symm (L.componentFieldClassMulEquiv D m E c))) = _
  rw [MulEquiv.symm_apply_apply]

/-- Entire action factors through same finite restriction for a compatible pair. -/
theorem scheme_finiteGaloisComponentRepresentation_restrict
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) (τ : E ≃ₐ[κ] E)
    (h : ∀ x, τ (algebraMap (AlgebraicClosure κ) E x) = algebraMap (AlgebraicClosure κ) E (σ x))
    (c : L.extendedComponentGroup D m E) :
    letI := L.schemeGaloisComponentAction D m E
    L.schemeFiniteGaloisComponentRepresentation D m E
      (L.componentScalarRestriction D m σ) c = τ • c := by
  letI := L.schemeGaloisComponentAction D m E
  letI := L.galoisComponentAction D m
  obtain ⟨d, rfl⟩ := (L.componentFieldClassMulEquiv D m E).surjective c
  rw [finiteGaloisComponentRepresentation_apply_fieldClass, finiteGaloisComponentRepresentation_apply,
    L.galoisComponentAction_oldClosure D m E σ τ h]

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- All finite automorphisms fix the same canonical reflection class. -/
theorem scheme_finiteGaloisComponentRepresentation_reflection
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.schemeFiniteGaloisComponentRepresentation D m E γ
      (L.extendedReflectionComponentElement D m E j hj) =
      L.extendedReflectionComponentElement D m E j hj := by
  change L.schemeFiniteGaloisComponentRepresentation D m E γ
    (L.componentFieldClassMulEquiv D m E (L.reflectionComponentElement D m j hj)) = _
  rw [finiteGaloisComponentRepresentation_apply_fieldClass, finiteGaloisComponentRepresentation_reflection]
  exact L.componentFieldClassMulEquiv_reflection D m E j hj
end Reflections
end LocalDensityMass.BasedLattice
