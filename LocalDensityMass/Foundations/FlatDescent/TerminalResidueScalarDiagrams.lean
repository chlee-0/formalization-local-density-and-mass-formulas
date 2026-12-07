import LocalDensityMass.Foundations.OrthogonalGroups.TerminalQuadraticPoint
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic

/-! Scalar triangles on the same residue tensor and its arbitrary
algebra tests. Ring maps supply every stage action and tower. The terminal point naturality then retains both matrix arrays. No older carrier or
quadratic source-coordinate provider is imported or redefined. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)

/-- Every stage scalar is the right tensor. -/
theorem terminalResidueStageScalar_apply (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    algebraMap (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) r =
      (1 : κ) ⊗ₜ[A] r := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

/-- The stage action retains the composite A-action on C_m. -/
theorem terminalResidueStageScalar_triangle (a : A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    algebraMap (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m)
        (algebraMap A (L.geometricDilatationStage D m).carrier a) =
      algebraMap A (L.componentResidueRing D m) a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (1 : κ) ⊗ₜ[A] algebraMap A (L.geometricDilatationStage D m).carrier a =
    D.reduction a ⊗ₜ[A] (1 : (L.geometricDilatationStage D m).carrier)
  exact (congrArg (fun f : A →+* L.componentResidueRing D m => f a)
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := A) (A := κ)
      (B := (L.geometricDilatationStage D m).carrier))).symm

/-- Tensor balancing supplies the entire A-R_m-C_m tower. -/
def terminalResidueStageScalarTower :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsScalarTower.of_algebraMap_eq (fun a => (L.terminalResidueStageScalar_triangle D m a).symm)

variable {T : Type u} [CommRing T] [Algebra κ T]

/-- F and includeRight construct the R_m scalars on T. -/
def terminalResidueTestStageAlgebra (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Algebra (L.geometricDilatationStage D m).carrier T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (f.toRingHom.comp (algebraMap (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m))).toAlgebra

/-- Every induced stage scalar is evaluated by the same f. -/
theorem terminalResidueTestStageAlgebra_apply
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T)
    (r : (L.geometricDilatationStage D m).carrier) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.terminalResidueTestStageAlgebra D m f
    algebraMap (L.geometricDilatationStage D m).carrier T r =
      f (algebraMap (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.terminalResidueTestStageAlgebra D m f
  rfl

/-- F.commutes and tensor balancing prove the receiving A triangle. -/
theorem terminalResidueTestStageScalar_triangle
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) (a : A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.terminalResidueTestStageAlgebra D m f
    algebraMap (L.geometricDilatationStage D m).carrier T
        (algebraMap A (L.geometricDilatationStage D m).carrier a) = algebraMap A T a := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.terminalResidueTestStageAlgebra D m f
  change f (algebraMap (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m)
    (algebraMap A (L.geometricDilatationStage D m).carrier a)) = algebraMap A T a
  rw [L.terminalResidueStageScalar_triangle D m a]
  change f (algebraMap κ (L.componentResidueRing D m) (D.reduction a)) =
    algebraMap κ T (D.reduction a)
  exact f.commutes (D.reduction a)

/-- The same arbitrary residue test supplies its A-R_m-T tower. -/
def terminalResidueTestStageScalarTower
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.terminalResidueTestStageAlgebra D m f
    IsScalarTower A (L.geometricDilatationStage D m).carrier T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.terminalResidueTestStageAlgebra D m f
  exact IsScalarTower.of_algebraMap_eq
    (fun a => (L.terminalResidueTestStageScalar_triangle D m f a).symm)

/-- Whole stage compatibility is derived from the maps, not supplied. -/
theorem terminalResidueTestStageScalar_compatible
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.terminalResidueTestStageAlgebra D m f
    ∀ r : (L.geometricDilatationStage D m).carrier,
      f (algebraMap (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) r) =
        algebraMap (L.geometricDilatationStage D m).carrier T r := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.terminalResidueTestStageAlgebra D m f
  intro r
  rfl

variable [IsAdicComplete (maximalIdeal A) A] (i : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

/-- Every residue test specializes the same terminal universal point. -/
theorem terminalResiduePoint_test
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D i
    letI := L.terminalResidueStageScalarTower D m
    letI := L.terminalResidueTestStageAlgebra D m f
    letI := L.terminalResidueTestStageScalarTower D m f
    let u := L.universalPoint D m
    let pc := QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i)
      (L.terminalResidueTensorIsometry D i m hm (T := L.componentResidueRing D m) u)
    let pt := QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.terminalResidueTensorIsometry D i m hm (T := T) u)
    pc.val.map (0 : Matrix
      (Fin (Module.finrank κ (L.Residual D i))) (Fin (Module.finrank κ (L.Residual D i))) κ) f =
        pt.val := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  letI := L.terminalResidueStageScalarTower D m
  letI := L.terminalResidueTestStageAlgebra D m f
  letI := L.terminalResidueTestStageScalarTower D m f
  let u : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier :=
    L.universalPoint D m
  have hR := L.terminalResidueTestStageScalar_compatible D m (T := T) f
  have h := QuadraticOrthogonal.isometryPoint_natural (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) f
    (L.terminalResidueTensorIsometry D i m hm (T := L.componentResidueRing D m) u)
    (L.terminalResidueTensorIsometry D i m hm (T := T) u)
    (L.terminalResidueTensorEquiv_natural D i m hm f hR u)
  exact congrArg Subtype.val h

/-- Both full matrix arrays retain every coefficient of the test. -/
theorem terminalResiduePoint_test_arrays
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D i
    letI := L.terminalResidueStageScalarTower D m
    letI := L.terminalResidueTestStageAlgebra D m f
    letI := L.terminalResidueTestStageScalarTower D m f
    ((L.terminalResidualQuadraticPointHom D i m hm
          (T := L.componentResidueRing D m) (L.universalPoint D m)).val.matrix).map f =
        (L.terminalResidualQuadraticPointHom D i m hm (T := T)
          (L.universalPoint D m)).val.matrix ∧
      ((L.terminalResidualQuadraticPointHom D i m hm
          (T := L.componentResidueRing D m) (L.universalPoint D m)).val.inverse).map f =
        (L.terminalResidualQuadraticPointHom D i m hm (T := T)
          (L.universalPoint D m)).val.inverse := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  letI := L.terminalResidueStageScalarTower D m
  letI := L.terminalResidueTestStageAlgebra D m f
  letI := L.terminalResidueTestStageScalarTower D m f
  have h := L.terminalResiduePoint_test D m i hm (T := T) f
  exact ⟨congrArg (fun q : NaiveOrthogonal.Point (0 : Matrix
      (Fin (Module.finrank κ (L.Residual D i))) (Fin (Module.finrank κ (L.Residual D i))) κ) T => q.matrix) h,
    congrArg (fun q : NaiveOrthogonal.Point (0 : Matrix
      (Fin (Module.finrank κ (L.Residual D i))) (Fin (Module.finrank κ (L.Residual D i))) κ) T => q.inverse) h⟩

/-- Entire receiving quotient operator follows the same residue test. -/
theorem terminalResiduePoint_test_vectors
    (f : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T)
    (z : letI := L.componentResidueRingAlgebra D m
      letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
      letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
      letI := L.residualModule D i
      (L.componentResidueRing D m) ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D i
    letI := L.terminalResidueStageScalarTower D m
    letI := L.terminalResidueTestStageAlgebra D m f
    letI := L.terminalResidueTestStageScalarTower D m f
    ScalarExtension.map f
        (L.terminalResidueTensorEquiv D i m hm (T := L.componentResidueRing D m)
          (L.universalPoint D m) z) =
      L.terminalResidueTensorEquiv D i m hm (T := T) (L.universalPoint D m)
        (ScalarExtension.map f z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D i
  letI := L.terminalResidueStageScalarTower D m
  letI := L.terminalResidueTestStageAlgebra D m f
  letI := L.terminalResidueTestStageScalarTower D m f
  exact L.terminalResidueTensorEquiv_natural D i m hm f
    (L.terminalResidueTestStageScalar_compatible D m f) (L.universalPoint D m) z
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.QuadraticOrthogonal
variable {k M S T : Type u} [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
  {r : ℕ} (b : Basis (Fin r) k M) (Q : QuadraticForm k M)

/-- Equality of the same full quadratic points is exactly equality of their
two-matrix points; both full Q membership proofs are retained. -/
theorem pointMap_eq_iff (φ : S →ₐ[k] T) (p : pointGroup b Q S) (q : pointGroup b Q T) :
    pointMap b Q φ p = q ↔ p.val.map (0 : Matrix (Fin r) (Fin r) k) φ = q.val := by
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h
end LocalDensityMass.QuadraticOrthogonal
