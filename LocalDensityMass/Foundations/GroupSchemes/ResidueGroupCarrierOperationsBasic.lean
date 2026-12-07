import LocalDensityMass.Foundations.AffineGeometry.Points.ResidueCarrierPointsBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTestsBasic

/-! Carrier operation laws for the same residue pullback group and stage hom. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing T] [Algebra κ T]

/-- Every residue evaluation is the full carrier projection
of the same pulled-back group point. -/
theorem residueCarrierPointsMulEquiv_coordinates (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    AffineEtaleReduction.coordinates (L.geometricDilatationStage D m).carrier
      (L.residueCarrierPointsMulEquiv D m p) =
        L.residueEvaluationCarrierHom D m
          (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.pointsMulEquiv_carrier (A := A) (k := κ)
    (L.geometricDilatationStage D m).carrier p

/-- The residue identity has EXACTLY the entire source counit. -/
theorem residueEvaluationCarrierHom_one (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.residueEvaluationCarrierHom D m
      (AffineEtaleReduction.coordinates (L.componentResidueRing D m)
        (1 : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m)) =
      (Algebra.ofId A T).comp
        (AffineEtaleReduction.counit (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.carrier_one (A := A) (k := κ) (L.geometricDilatationStage D m).carrier

/-- The residue inverse preserves the whole source coinverse. -/
theorem residueEvaluationCarrierHom_inv (m : ℕ)
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.residueEvaluationCarrierHom D m
      (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p⁻¹) =
      (L.residueEvaluationCarrierHom D m
        (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p)).comp
          (AffineEtaleReduction.coinverse (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.carrier_inv (A := A) (k := κ) (L.geometricDilatationStage D m).carrier p

/-- Entire residue product coefficients are the carrier
comultiplication followed by the true receiving pair map. -/
theorem residueEvaluationCarrierHom_mul (m : ℕ)
    (p q : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.residueEvaluationCarrierHom D m
      (AffineEtaleReduction.coordinates (L.componentResidueRing D m) (p * q)) =
      (Algebra.TensorProduct.productMap
        (L.residueEvaluationCarrierHom D m
          (AffineEtaleReduction.coordinates (L.componentResidueRing D m) p))
        (L.residueEvaluationCarrierHom D m
          (AffineEtaleReduction.coordinates (L.componentResidueRing D m) q))).comp
            (AffineEtaleReduction.comultiplication (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.carrier_mul (A := A) (k := κ) (L.geometricDilatationStage D m).carrier p q

/-- Whole carrier agreement determines every residue tensor coefficient,
without receiving faithfulness, smoothness or reducedness. -/
theorem residueEvaluationCarrierHom_injective (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    Function.Injective (L.residueEvaluationCarrierHom D m (T := T)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  intro f g h
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    have ht : a ⊗ₜ[A] r = algebraMap κ (L.componentResidueRing D m) a * (1 ⊗ₜ[A] r) := by
      change a ⊗ₜ[A] r = (a ⊗ₜ[A] 1) * (1 ⊗ₜ[A] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, map_mul, f.commutes, g.commutes]
    congr 1
    exact AlgHom.congr_fun h r
end LocalDensityMass.BasedLattice
