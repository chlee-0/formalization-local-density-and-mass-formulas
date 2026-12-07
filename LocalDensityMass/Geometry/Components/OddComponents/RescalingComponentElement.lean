import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRelations
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup
import LocalDensityMass.Geometry.WallForm.WallUnaryReflection

/-! The same integral reflection at levels i and i+2 has the same
component-group class (`lem:beta-rescaling-relations`). -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

namespace RescalingVector
variable {L D} {i : ℕ}

/-- Both matrices of the integral reflection agree. -/
theorem integralReflectionNaivePoint_eq (v : L.RescalingVector D i) :
    L.integralReflectionNaivePoint D.uniformizer (i + 2)
        D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit =
      L.integralReflectionNaivePoint D.uniformizer i
        D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit := by
  apply NaiveOrthogonal.Point.ext
  · exact congrArg (fun e : L.IntegralIsometry L =>
      LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
        e.toLinearEquiv.toLinearMap) v.reflection_eq
  · exact congrArg (fun e : L.IntegralIsometry L =>
      LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
        e.toLinearEquiv.symm.toLinearMap) v.reflection_eq

/-- Scalar comparison preserves the entire reflection point. -/
theorem reflectionMatrixPoint_eq (v : L.RescalingVector D i) :
    L.reflectionMatrixPoint D.uniformizer (i + 2) D.uniformizer_irreducible.ne_zero
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer (i + 2)
          D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit) =
      L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer i
          D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit) := by
  rw [← L.integralReflectionNaivePoint_scalar (T := A) D.uniformizer (i + 2)
        D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit,
      ← L.integralReflectionNaivePoint_scalar (T := A) D.uniformizer i
        D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit,
      v.integralReflectionNaivePoint_eq]

/-- The lower endpoint belongs to the residual support. -/
theorem mem_residualIndices (v : L.RescalingVector D i) :
    i ∈ L.residualIndices D :=
  (Finset.mem_filter.mp v.odd_endpoints.1).1

/-- The upper endpoint belongs to the residual support. -/
theorem mem_residualIndices_add_two (v : L.RescalingVector D i) :
    i + 2 ∈ L.residualIndices D :=
  (Finset.mem_filter.mp v.odd_endpoints.2).1

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The two reductions are equal as points of the same geometric group. -/
theorem reflectionGeometricGroupPoint_eq (m : ℕ) (v : L.RescalingVector D i) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.reflectionGeometricGroupPoint D m (i + 2) A (Algebra.ofId A _)
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer (i + 2)
          D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit) =
      L.reflectionGeometricGroupPoint D m i A (Algebra.ofId A _)
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer i
          D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply Over.OverMorphism.ext
  change geometricAlgebraPoint D _ A (Algebra.ofId A _)
      (L.isometryAlgebraMap D m A
        (L.reflectionMatrixPoint D.uniformizer (i + 2) D.uniformizer_irreducible.ne_zero
          (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer (i + 2)
            D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit))) =
    geometricAlgebraPoint D _ A (Algebra.ofId A _)
      (L.isometryAlgebraMap D m A
        (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
          (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer i
            D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit)))
  rw [v.reflectionMatrixPoint_eq]

/-- Projecting the equal points identifies their canonical classes. -/
theorem reflectionComponentElement_eq (m : ℕ) (v : L.RescalingVector D i) :
    L.reflectionComponentElement D m i v.mem_residualIndices =
      L.reflectionComponentElement D m (i + 2) v.mem_residualIndices_add_two := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  rw [← L.reflectionComponentElement_value D m i v.mem_residualIndices A
        (Algebra.ofId A _)
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer i
          D.uniformizer_irreducible.ne_zero v.lowerVector v.lower_unit),
      ← L.reflectionComponentElement_value D m (i + 2) v.mem_residualIndices_add_two A
        (Algebra.ofId A _)
        (L.tensorReflectionPointOfIntegral (T := A) D.uniformizer (i + 2)
          D.uniformizer_irreducible.ne_zero v.upperVector v.upper_unit)]
  exact congrArg (fun p => L.componentProjection D m p)
    (reflectionGeometricGroupPoint_eq m v).symm

end RescalingVector

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The source rescaling relation in the constructed component group,
with both odd endpoints derived and all membership proofs allowed. -/
theorem reflectionComponentElement_rescaling (m i : ℕ)
    (hi : L.RescalingCondition D i) :
    i ∈ L.oddResidualIndices D ∧ i + 2 ∈ L.oddResidualIndices D ∧
      ∀ (h₁ : i ∈ L.residualIndices D) (h₂ : i + 2 ∈ L.residualIndices D),
        L.reflectionComponentElement D m i h₁ =
          L.reflectionComponentElement D m (i + 2) h₂ := by
  obtain ⟨v⟩ := L.exists_rescalingVector D i hi
  refine ⟨v.odd_endpoints.1, v.odd_endpoints.2, ?_⟩
  intro h₁ h₂
  exact RescalingVector.reflectionComponentElement_eq m v

end LocalDensityMass.BasedLattice
