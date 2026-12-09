import LocalDensityMass.Foundations.FiniteGroups.ScalarTestAssociativityInstances
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroupsScheme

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
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
attribute [local instance]
  testAssociativityRingCommRing
  testAssociativityRingAlgebra
  testAssociativityResidueCommRing
  testAssociativityResidueAlgebra
  testAssociativityKappaAlgebra
  testAssociativityKappaTower
  testAssociativitySourceRight
  testAssociativitySourceGroup
  testAssociativityFieldCommRing
  testAssociativityFieldRight
  testAssociativityFieldGroup
  testAssociativityTargetRight
  testAssociativityTargetModule
  testAssociativityTargetGroup
  testAssociativityClassGroup
  testAssociativityClassFinite
  testAssociativityClassFintype
  testAssociativityClassDecidable
  testAssociativityFunctionAlgebra
  testAssociativityOwnFieldGroup
  testAssociativityResidueGroup
  testAssociativityInvariantGroup

/-- Three actual scalar steps retain the ENTIRE original native Pi square. -/
theorem scalarTest_triple_pi (σ τ υ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestTarget D m E σ
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
      (L.scalarTestTarget D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
        (L.scalarTestTarget D m E υ X (p ≫ L.functionGroupMap D m E))) =
    L.scalarTestSource D m E σ
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X))
      (L.scalarTestSource D m E τ (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
        (L.scalarTestSource D m E υ X p)) ≫ L.functionGroupMap D m E := by
  rw [scalarTest_pi, scalarTest_pi, scalarTest_pi]

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- SAME whole canonical reflected target point is fixed by all three scalar steps. -/
theorem scalarTargetPoints_triple_reflection (σ τ υ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let p := L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E
    L.scalarTargetPoints D m E σ
      (L.scalarTargetPoints D m E τ (L.scalarTargetPoints D m E υ p)) = p := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  dsimp only
  rw [scalarTargetPoints_reflection, scalarTargetPoints_reflection,
    scalarTargetPoints_reflection]
end Reflections
end LocalDensityMass.BasedLattice
