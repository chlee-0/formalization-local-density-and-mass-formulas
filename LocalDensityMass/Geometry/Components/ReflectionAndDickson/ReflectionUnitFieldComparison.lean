import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitTriangle
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitField
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionLiteralActions
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorBinding
import LocalDensityMass.Foundations.FlatDescent.GeometricTensorVectorRealization

/-! The evaluated unit family and the source phi points use
one whole receiving parameter map, at every terminal stage. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

section Receiving
variable {T : Type u} [CommRing T] [Algebra κ T]

/-- The entire parameter map receives scalars through the tensor quotient. -/
def reflectionUnitReceivingParameter
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    R →ₐ[A] T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A κ Bred := inferInstance
  exact (η.restrictScalars A).comp (L.reflectionReducedParameterMap D i)

/-- The whole A-algebra homomorphism equality keeps all localized coefficients and the inverse. -/
theorem reflectionUnitReceivingParameter_eq
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    L.reflectionUnitReceivingParameter D i η =
      (η.restrictScalars A).comp (L.reflectionReducedParameterMap D i) := by
  rfl

/-- The universal norm-to-residual vector follows the same whole parameter map. -/
theorem reflectionUnitReceivingVector
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D i
    ScalarExtension.map η (L.residueTensorProjection D (T := Bred) i
      ((pUniversal).map (L.reflectionReducedParameterMap D i)).vector) =
      L.residueTensorProjection D (T := T) i
        ((pUniversal).map (L.reflectionUnitReceivingParameter D i η)).vector := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  change ScalarExtension.map η (L.residueTensorProjection D (T := Bred) i
      (ScalarExtension.map (L.reflectionReducedParameterMap D i) (pUniversal).vector)) =
    L.residueTensorProjection D (T := T) i
      (ScalarExtension.map (L.reflectionUnitReceivingParameter D i η) (pUniversal).vector)
  rw [L.residueTensorProjection_receiving_natural, ScalarExtension.map_comp,
    ← L.reflectionUnitReceivingParameter_eq D i η]
end Receiving

variable [IsAdicComplete (maximalIdeal A) A]
section Field
variable {K : Type u} [Field K] [Algebra κ K]

/-- The phi point is the evaluated whole unit point. Every other full factor is one. -/
def reflectionUnitFieldComparison
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  let τ := L.reflectionUnitReceivingParameter D i η
  ∀ (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m),
    L.reflectionFullQuadraticPoint D i m hm i τ =
      QuadraticOrthogonal.pointMap (T := Bred) (U := K) (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) η (L.reflectionUniversalUnitPoint D i) ∧
    ∀ j : ℕ, j ≠ i →
      letI := L.residualModule D j
      L.reflectionFullQuadraticPoint D i m hm j τ = 1

/-- The field comparison uses the existing ONE-lift field formula without a caller certificate. -/
theorem reflectionUnitFieldPoints [Algebra.IsAlgebraic κ K]
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] K) : L.reflectionUnitFieldComparison D i η := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap κ K).injective 2
  letI := L.residualModule D i
  let τ := L.reflectionUnitReceivingParameter D i η
  have hLiteral := L.reflectionLiteralFieldActions D i τ
  dsimp only [reflectionLiteralActions] at hLiteral
  obtain ⟨hw, hActions⟩ := hLiteral
  let p := (pUniversal).map (L.reflectionReducedParameterMap D i)
  obtain ⟨hUnitNorm, hUnit⟩ := L.reflectionUnitPoint_field (T := Bred) (K := K) D i η p
  have hvec := L.reflectionUnitReceivingVector (T := K) D i η
  dsimp only [p] at hUnit
  dsimp only [reflectionUnitFieldComparison]
  intro m hm
  constructor
  · exact (hActions m hm).1.trans (by
      simpa only [reflectionUniversalUnitPoint, hvec] using hUnit.symm)
  · exact (hActions m hm).2
end Field
end LocalDensityMass.BasedLattice
