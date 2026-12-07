import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.PointRecoveryBasic

/-! Complete smooth integral point residue evaluation on the same
tensor carrier, with both scalar projections and both matrix arrays. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra κ T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S)

/-- The old integral lift has its special-fibre coordinate evaluation. -/
def smoothResidueEvaluation :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  exact Algebra.TensorProduct.lift (Algebra.ofId κ T)
    (ρ.comp (L.isometryAlgebraMap D m S p)) (fun _ _ => Commute.all _ _)

/-- Every residue tensor coefficient has its integral evaluation. -/
theorem smoothResidueEvaluation_tmul (a : κ)
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ p (a ⊗ₜ[A] r) =
      algebraMap κ T a * ρ (L.isometryAlgebraMap D m S p r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  rfl

/-- The left tensor coefficients retain the same receiving kappa map. -/
theorem smoothResidueEvaluation_includeLeft (a : κ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ p (a ⊗ₜ[A] 1) = algebraMap κ T a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  rw [L.smoothResidueEvaluation_tmul D m ρ p]
  simp only [map_one, mul_one]

/-- Every right tensor coefficient recovers the whole integral map. -/
theorem smoothResidueEvaluation_includeRight
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ p (1 ⊗ₜ[A] r) =
      ρ (L.isometryAlgebraMap D m S p r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  rw [L.smoothResidueEvaluation_tmul D m ρ p]
  simp only [map_one, one_mul]

/-- Both universal matrix arrays evaluate to the same old integral point. -/
theorem smoothResidueEvaluation_pointArrays (j k : Fin n) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ p
        (1 ⊗ₜ[A] (L.universalPoint D m).matrix j k) = ρ (p.matrix j k) ∧
      L.smoothResidueEvaluation D m ρ p
        (1 ⊗ₜ[A] (L.universalPoint D m).inverse j k) = ρ (p.inverse j k) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  have h := L.universalPoint_lift D m p
  have hf := congrArg (fun q : NaiveOrthogonal.Point L.gram S => q.matrix j k) h
  have hi := congrArg (fun q : NaiveOrthogonal.Point L.gram S => q.inverse j k) h
  change L.isometryAlgebraMap D m S p
    ((L.universalPoint D m).matrix j k) = p.matrix j k at hf
  change L.isometryAlgebraMap D m S p
    ((L.universalPoint D m).inverse j k) = p.inverse j k at hi
  constructor
  · rw [L.smoothResidueEvaluation_includeRight D m ρ p, hf]
  · rw [L.smoothResidueEvaluation_includeRight D m ρ p, hi]

end LocalDensityMass.BasedLattice
