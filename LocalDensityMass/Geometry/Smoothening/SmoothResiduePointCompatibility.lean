import LocalDensityMass.Foundations.AffineGeometry.Points.ResidueCarrierPointsProjection
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroupBasic
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationBasic

/-! Whole compatibility with smooth integral points and their residue point hom. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] smoothIntegralGeometricGroup smoothIntegralComponentGroup
variable (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]

variable {T : Type u} [CommRing T] [Algebra κ T]
variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S)

/-- The entire residue evaluation recovers the same smooth integral point. -/
theorem smoothResidueEvaluation_points :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.residueCarrierPointsMulEquiv D m
        (AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p)) =
      AffineEtaleReduction.affineMap ρ ≫ L.smoothIsometryPointHom D S m p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  apply Over.OverMorphism.ext
  refine (L.residueCarrierPointsMulEquiv_firstProjection D m
    (AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p))).trans ?_
  rw [L.smoothIsometryPointHom_coordinates D S m p]
  change Spec.map (CommRingCat.ofHom (L.smoothResidueEvaluation D m ρ p).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : (L.geometricDilatationStage D m).carrier →ₐ[A]
          L.componentResidueRing D m).toRingHom) =
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (L.isometryAlgebraMap D m S p).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact L.smoothResidueEvaluation_includeRight D m ρ p r

/-- The inverse recovers the entire residue point of this integral test. -/
theorem smoothResidueEvaluation_points_symm :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    (L.residueCarrierPointsMulEquiv D m).symm
        (AffineEtaleReduction.affineMap ρ ≫ L.smoothIsometryPointHom D S m p) =
      AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  apply (L.residueCarrierPointsMulEquiv D m).injective
  rw [MulEquiv.apply_symm_apply, L.smoothResidueEvaluation_points D S m ρ p]

/-- Smooth integral points give a hom to the same residue point group. -/
def smoothResiduePointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    NaiveOrthogonal.Point L.gram S →*
      (AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact (L.residueCarrierPointsMulEquiv D m).symm.toMonoidHom.comp
    ((AffineEtaleReduction.pointsMap (L.geometricDilatationStage D m).carrier ρ).comp
      (L.smoothIsometryPointHom D S m))

/-- This hom is literally the entire smooth residue evaluation. -/
theorem smoothResiduePointHom_coordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    L.smoothResiduePointHom D S m ρ p =
      AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact L.smoothResidueEvaluation_points_symm D S m ρ p

/-- The entire residue evaluation of the identity is the same named group identity. -/
theorem smoothResidueEvaluation_points_one :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    AffineEtaleReduction.affineMap
        (L.smoothResidueEvaluation D m ρ (1 : NaiveOrthogonal.Point L.gram S)) =
      (1 : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact (L.smoothResiduePointHom_coordinates D S m ρ 1).symm.trans
    (L.smoothResiduePointHom D S m ρ).map_one

/-- Every smooth integral inverse retains the entire named residue inverse. -/
theorem smoothResidueEvaluation_points_inv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p⁻¹) =
      (AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p))⁻¹ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact (L.smoothResiduePointHom_coordinates D S m ρ p⁻¹).symm.trans
    (((L.smoothResiduePointHom D S m ρ).map_inv p).trans
      (congrArg (fun x : AffineEtaleReduction.affine (A := κ) T ⟶
        L.componentResidueObject D m => x⁻¹)
        (L.smoothResiduePointHom_coordinates D S m ρ p)))

/-- Every pair of smooth integral points retains the entire named residue product. -/
theorem smoothResidueEvaluation_points_mul (q : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ (p * q)) =
      AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p) *
        AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ q) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact (L.smoothResiduePointHom_coordinates D S m ρ (p * q)).symm.trans
    (((L.smoothResiduePointHom D S m ρ).map_mul p q).trans
      (congrArg₂ (fun x y : AffineEtaleReduction.affine (A := κ) T ⟶
        L.componentResidueObject D m => x * y)
        (L.smoothResiduePointHom_coordinates D S m ρ p)
        (L.smoothResiduePointHom_coordinates D S m ρ q)))

end LocalDensityMass.BasedLattice
