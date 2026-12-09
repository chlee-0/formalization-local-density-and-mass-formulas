import LocalDensityMass.Foundations.FiniteGroups.IntegralSemilinearPoints
import LocalDensityMass.Foundations.Representations.SemilinearPointAction

/-! Entire integral and canonical reflection points are fixed by the
same semilinear maps and left point action. -/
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
local instance fixedIntegralRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance fixedIntegralRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance fixedIntegralResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance fixedIntegralResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance fixedIntegralKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance fixedIntegralKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance fixedIntegralSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance fixedIntegralSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance fixedIntegralFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance fixedIntegralFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance fixedIntegralFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance fixedIntegralFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance fixedIntegralResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m


local instance fixedIntegralGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance fixedIntegralOldRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)

/-- Same integral point reduced through both pullback projections. -/
def integralGeometricGroupPoint (f : (L.geometricDilatationStage D m).carrier →ₐ[A] A) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ComponentPointGroup.Points (L.geometricModelGroup D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Over.homMk (geometricAlgebraPoint D _ A (Algebra.ofId A _) f)
    (geometricAlgebraPoint_snd D _ A (Algebra.ofId A _) f)

/-- Every integral coordinate is its A-to-kappa reduction. -/
theorem integralGeometricGroupPoint_coordinates (f : (L.geometricDilatationStage D m).carrier →ₐ[A] A)
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.geometricPointCoordinates D m (L.integralGeometricGroupPoint D m f) r =
      algebraMap κ (AlgebraicClosure κ) (D.reduction (f r)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  have h : ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
      (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
      (L.integralGeometricGroupPoint D m f) =
    AffineEtaleReduction.affineMap ((Algebra.ofId A (AlgebraicClosure κ)).comp f) := by
    apply Over.OverMorphism.ext
    exact geometricAlgebraPoint_fst D _ A (Algebra.ofId A _) f
  change AffineEtaleReduction.coordinates _ (ScalarFiber.pointToBase _ _ _) r = _
  change AffineEtaleReduction.coordinates _ (ScalarFiber.pointToBase (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)
    (L.integralGeometricGroupPoint D m f)) r = _
  rw [h, AffineEtaleReduction.coordinates_affineMap]
  rfl

/-- All extended integral point coefficients retain both residue and field scalars. -/
theorem integralExtendedPoint_recovery (f : (L.geometricDilatationStage D m).carrier →ₐ[A] A)
    (b : κ) (r : (L.geometricDilatationStage D m).carrier) (a : E) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ComponentAffine.fieldPointCoordinates
      (L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f))
      (L.residueRecovery D m E ((b ⊗ₜ[A] r) ⊗ₜ[κ] a)) =
    algebraMap κ E (b * D.reduction (f r)) * a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  rw [residueRecovery_tmul, residueTensorEquiv_tmul, mul_one]
  let p := L.integralGeometricGroupPoint D m f
  let q := p ≫ (L.geometricComponentRingGroupIso D m).hom
  have he (z : L.geometricComponentRing D m) :
      ComponentAffine.fieldPointCoordinates (L.extendedGeometricPointMap D m E p)
        (z ⊗ₜ[AlgebraicClosure κ] a) =
      algebraMap (AlgebraicClosure κ) E (ComponentAffine.fieldPointCoordinates q z) * a := by
    have hz : z ⊗ₜ[AlgebraicClosure κ] a = (z ⊗ₜ[AlgebraicClosure κ] 1) * (1 ⊗ₜ[AlgebraicClosure κ] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hz]
    rw [map_mul]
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
  rw [geometricTensorPointCoordinates_tmul, integralGeometricGroupPoint_coordinates, map_mul]
  congr 1
  change algebraMap κ E (D.reduction (f r)) * algebraMap κ E b = algebraMap κ E (b * D.reduction (f r))
  rw [map_mul, mul_comm]

/-- Every integral point is fixed as a whole point by every kappa-automorphism. -/
theorem scalarPoints_integral (τ : E ≃ₐ[κ] E)
    (f : (L.geometricDilatationStage D m).carrier →ₐ[A] A) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.scalarPoints D m E τ
      (L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f)) =
    L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  let ε : L.componentResidueRing D m →ₐ[κ] κ :=
    Algebra.TensorProduct.lift (AlgHom.id κ κ) ((Algebra.ofId A κ).comp f)
      (fun _ _ => Commute.all _ _)
  apply IntegralSemilinearPoint.fixed (L.residueRecovery D m E) τ
    (L.scalarRingEquiv D m E τ) (L.scalarRingEquiv_recovery D m E τ)
    _ _ (L.scalarPoints_coordinates D m E τ _) ε
  intro s a
  induction s using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, TensorProduct.zero_tmul, zero_mul]
    let p := L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f)
    exact (congrArg (ComponentAffine.fieldPointCoordinates p)
      (L.residueRecovery D m E).map_zero).trans
        (ComponentAffine.fieldPointCoordinates p).map_zero
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
    let p := L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f)
    exact (congrArg (ComponentAffine.fieldPointCoordinates p)
      ((L.residueRecovery D m E).map_add (x ⊗ₜ[κ] a) (y ⊗ₜ[κ] a))).trans
        (((ComponentAffine.fieldPointCoordinates p).map_add _ _).trans
          (congrArg₂ (· + ·) hx hy))
  | tmul b r => exact L.integralExtendedPoint_recovery D m E f b r a

/-- Same inverse-scalar left action fixes the complete integral point. -/
theorem galoisPointAction_integral (τ : E ≃ₐ[κ] E)
    (f : (L.geometricDilatationStage D m).carrier →ₐ[A] A) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.galoisPointAction D m E
    τ • L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f) =
      L.extendedGeometricPointMap D m E (L.integralGeometricGroupPoint D m f) :=
  L.scalarPoints_integral D m E τ.symm f

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Equality with the same source-derived canonical A-reflection representative. -/
theorem integralGeometricGroupPoint_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.integralGeometricGroupPoint D m (L.isometryAlgebraMap D m A
      (L.reflectionMatrixPoint D.uniformizer j D.uniformizer_irreducible.ne_zero (L.reflectionRepresentative D j hj))) =
    L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj) := rfl

/-- Every scalar map fixes the entire retained canonical reflection POINT. -/
theorem scalarPoints_reflection (τ : E ≃ₐ[κ] E) (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.scalarPoints D m E τ (L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj))) =
    L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) :=
  L.scalarPoints_integral D m E τ _

/-- The left point action fixes the same full canonical A-reflection point. -/
theorem galoisPointAction_reflection (τ : E ≃ₐ[κ] E) (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.galoisPointAction D m E
    τ • L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) =
    L.extendedGeometricPointMap D m E
      (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) :=
  L.scalarPoints_reflection D m E τ.symm j hj
end Reflections
end LocalDensityMass.BasedLattice
