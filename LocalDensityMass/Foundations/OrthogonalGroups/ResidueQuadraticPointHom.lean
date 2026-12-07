import LocalDensityMass.Foundations.GroupSchemes.ResidueGroupCarrierOperationsBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticOperationCoordinatesBasic

/-! Full quadratic point hom on all residue-algebra
 tests, derived from the pullback operations and universal smooth product. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing T] [Algebra κ T]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
/-- Residue-identity maps to the same full quadratic identity,
including both complete target matrix arrays. -/
theorem residueQuadraticCoordinates_one_test :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((AffineEtaleReduction.coordinates (L.componentResidueRing D m)
        (1 : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m)).comp
          (L.residueQuadraticCoordinates D m hm i)) = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  let ρ : A →ₐ[A] T := Algebra.ofId A T
  have he : AffineEtaleReduction.coordinates (L.componentResidueRing D m)
      (1 : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) =
      L.smoothResidueEvaluation D m ρ (1 : NaiveOrthogonal.Point L.gram A) := by
    apply L.residueEvaluationCarrierHom_injective D m
    rw [L.residueEvaluationCarrierHom_one D m,
      L.smoothResidueEvaluation_carrier D m ρ, L.isometryAlgebraMap_one D m]
    change (Algebra.ofId A T).comp _ =
      (Algebra.ofId A T).comp ((AlgHom.id A A).comp _)
    rw [AlgHom.id_comp]
  rw [he]
  exact L.residueQuadraticCoordinates_smoothLift_one D m hm i ρ

/-- The residue group product gives the full receiving quadratic
product on every algebra. No receiving smoothness or reducedness is needed. -/
theorem residueQuadraticCoordinates_mul_test
    (p q : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((AffineEtaleReduction.coordinates (L.componentResidueRing D m) (p * q)).comp
        (L.residueQuadraticCoordinates D m hm i)) =
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        ((AffineEtaleReduction.coordinates (L.componentResidueRing D m) p).comp
          (L.residueQuadraticCoordinates D m hm i)) *
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        ((AffineEtaleReduction.coordinates (L.componentResidueRing D m) q).comp
          (L.residueQuadraticCoordinates D m hm i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  let R := (L.geometricDilatationStage D m).carrier
  letI : Algebra.Smooth A R := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : Algebra.Smooth A (R ⊗[A] R) := Algebra.Smooth.comp A R _
  let cp := L.residueEvaluationCarrierHom D m
    (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p)
  let cq := L.residueEvaluationCarrierHom D m
    (AffineEtaleReduction.coordinates (L.componentResidueRing D m) q)
  let ρ : R ⊗[A] R →ₐ[A] T := Algebra.TensorProduct.productMap cp cq
  let uL := NaiveOrthogonal.Point.mapHom L.gram
    (Algebra.TensorProduct.includeLeft : R →ₐ[A] R ⊗[A] R) (L.universalPoint D m)
  let uR := NaiveOrthogonal.Point.mapHom L.gram
    (Algebra.TensorProduct.includeRight : R →ₐ[A] R ⊗[A] R) (L.universalPoint D m)
  have hp : L.smoothResidueEvaluation D m ρ uL =
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) p := by
    apply L.residueEvaluationCarrierHom_injective D m
    rw [L.smoothResidueEvaluation_carrier D m ρ]
    change ρ.comp (L.isometryAlgebraMap D m (R ⊗[A] R) uL) = cp
    rw [L.isometryAlgebraMap_universal_map D m hm]
    apply AlgHom.ext
    intro r
    change cp r * cq 1 = cp r
    rw [map_one, mul_one]
  have hq : L.smoothResidueEvaluation D m ρ uR =
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) q := by
    apply L.residueEvaluationCarrierHom_injective D m
    rw [L.smoothResidueEvaluation_carrier D m ρ]
    change ρ.comp (L.isometryAlgebraMap D m (R ⊗[A] R) uR) = cq
    rw [L.isometryAlgebraMap_universal_map D m hm]
    apply AlgHom.ext
    intro r
    change cp 1 * cq r = cq r
    rw [map_one, one_mul]
  have hpq : L.smoothResidueEvaluation D m ρ (uL * uR) =
      AffineEtaleReduction.coordinates (L.componentResidueRing D m) (p * q) := by
    apply L.residueEvaluationCarrierHom_injective D m
    rw [L.smoothResidueEvaluation_carrier D m ρ]
    change ρ.comp (L.isometryAlgebraMap D m (R ⊗[A] R) (uL * uR)) = _
    rw [L.isometryAlgebraMap_universal_product D m hm,
      L.residueEvaluationCarrierHom_mul D m]
  rw [← hp, ← hq, ← hpq]
  exact L.residueQuadraticCoordinates_smoothLift_mul D m hm i ρ uL uR

/-- Source-to-full quadratic point MonoidHom on every residue-algebra test. The domain is the pulled-back group. -/
def residueQuadraticPointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    (AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) →*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  exact
    { toFun := fun p => QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) ((AffineEtaleReduction.coordinates (L.componentResidueRing D m) p).comp
          (L.residueQuadraticCoordinates D m hm i))
      map_one' := L.residueQuadraticCoordinates_one_test D m hm i
      map_mul' := L.residueQuadraticCoordinates_mul_test D m hm i }
end LocalDensityMass.BasedLattice
