import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedFamily
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitCoordinateNaturality

/-! Whole quadratic coordinate maps after every algebraic-field
specialization of the same reduced universal parameter fibre. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- The full phi_j coordinates on the same reduced parameter ring. -/
def reflectionReducedFullCoordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residualQuadraticRing D j →ₐ[κ] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact (L.reflectionReducedFamilyCoordinates D m i).comp
    (L.residueQuadraticCoordinates D m hm j)

/-- Evaluation preserves the entire target map, not just selected entries. -/
theorem reflectionReducedFullCoordinates_receiving
    {T : Type u} [CommRing T] [Algebra κ T]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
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
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    η.comp (L.reflectionReducedFullCoordinates D i m hm j) =
      (L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) (T := T)
        (L.reflectionUnitReceivingParameter D i η)).comp
          (L.residueQuadraticCoordinates D m hm j) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  change η.comp ((L.reflectionReducedFamilyCoordinates D m i).comp
    (L.residueQuadraticCoordinates D m hm j)) = _
  rw [← AlgHom.comp_assoc, L.reflectionReducedFamilyCoordinates_receiving]

section Field
variable {K : Type u} [Field K] [Algebra κ K]

/-- Every terminal coordinate map and every other factor have their exact full field values. -/
def reflectionFullCoordinateFieldComparison
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] K) : Prop :=
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  ∀ (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m),
    η.comp (L.reflectionReducedFullCoordinates D i m hm i) =
      η.comp (L.reflectionUniversalUnitCoordinates D i) ∧
    ∀ j : ℕ, j ≠ i →
      letI := L.residualModule D j
      η.comp (L.reflectionReducedFullCoordinates D i m hm j) =
        (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
          (L.residualQuadratic D j)).symm 1

/-- The base-field points imply equality of whole receiving coordinate homomorphisms. -/
theorem reflectionFullCoordinateFieldPoints [Algebra.IsAlgebraic κ K]
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] K) : L.reflectionFullCoordinateFieldComparison D i η := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  let τ := L.reflectionUnitReceivingParameter D i η
  have hPoints := L.reflectionUnitFieldPoints D i η
  dsimp only [reflectionUnitFieldComparison] at hPoints
  dsimp only [reflectionFullCoordinateFieldComparison]
  intro m hm
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  constructor
  · apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i)).injective
    calc
      _ = L.reflectionFullQuadraticPoint D i m hm i τ := by
        rw [L.reflectionReducedFullCoordinates_receiving]
        rfl
      _ = QuadraticOrthogonal.pointMap (T := Bred) (U := K)
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) η
          (L.reflectionUniversalUnitPoint D i) := (hPoints m hm).1
      _ = _ := by
        exact (L.reflectionUniversalUnitCoordinates_natural (T := K) D i η).symm
  · intro j hj
    letI := L.residualModule D j
    apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j)).injective
    calc
      _ = L.reflectionFullQuadraticPoint D i m hm j τ := by
        rw [L.reflectionReducedFullCoordinates_receiving]
        rfl
      _ = 1 := (hPoints m hm).2 j hj
      _ = _ := (Equiv.apply_symm_apply _ _).symm

end Field
end LocalDensityMass.BasedLattice
