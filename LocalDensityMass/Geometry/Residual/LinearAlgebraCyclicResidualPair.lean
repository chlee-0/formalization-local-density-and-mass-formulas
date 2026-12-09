import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelCoordinates
import LocalDensityMass.Foundations.Representations.LinearAlgebraCyclicCharacterProjectors

/-! Source-target residual action of the same complete integral group
point, through both whole residue projections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction PolynomialCyclicSplit
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance cyclicResidualSourceGroup :
    GrpObj (affine (A := A) (L.geometricDilatationStage D m).carrier) :=
  (L.geometricDilatationStage D m).group
local instance cyclicResidualResidueGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance cyclicResidualReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm

variable {E : Type u} [CommRing E] [Algebra κ E]

omit [IsAdicComplete (maximalIdeal A) A] in
/-- The old complete-lift residue comparison retains the entire carrier map. -/
theorem residueIntegralModelPoints_carrier
    (q : affine (A := κ) E ⟶ L.componentResidueObject D m) :
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    letI := L.componentResidueRingAlgebra D m
    coordinates (L.geometricDilatationStage D m).carrier (L.residueIntegralModelPoints D m E q) =
      L.residueEvaluationCarrierHom D m (coordinates (L.componentResidueRing D m) q) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact L.residueCarrierPointsMulEquiv_coordinates D m q

variable (O : Type u) [CommRing O] [Algebra A O] [Algebra.Smooth A O]

include hm in
/-- Smooth-point recovery retains all source coefficients of the same g. -/
theorem smoothMatrixPoints_sourceCoordinates
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier) :
    L.isometryAlgebraMap D m O (L.smoothMatrixPoints D m O g) =
      coordinates (L.geometricDilatationStage D m).carrier g := by
  let f := coordinates (L.geometricDilatationStage D m).carrier g
  have hp : NaiveOrthogonal.Point.mapHom L.gram f (L.universalPoint D m) =
      L.smoothMatrixPoints D m O g := by
    change NaiveOrthogonal.represented L.gram (f.comp (L.geometricDilatationSourceCoordinateMap D m)) = _
    rw [← L.smoothMatrixPoints_coordinates D m O g,NaiveOrthogonal.represented_lift]
  rw [← hp,L.isometryAlgebraMap_universal_map D m hm]

/-- Whole integral norm inclusion reflects the eigenvector equation. -/
theorem cyclicNorm_eigen (s : ℕ)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (c : O) (b : O ⊗[A] L.normLattice D.uniformizer s)
    (hb : L.cyclicOperator D m O g (L.tensorNormInclusion D.uniformizer s b) =
      c • L.tensorNormInclusion D.uniformizer s b) :
    L.smoothPointNormTensorEquiv D s (L.smoothMatrixPoints D m O g) b = c • b := by
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer s)
  change L.scalarCoordinates (L.tensorNormInclusion D.uniformizer s _) =
    L.scalarCoordinates (L.tensorNormInclusion D.uniformizer s _)
  apply congrArg L.scalarCoordinates
  rw [L.smoothPointNormTensorEquiv_inclusion,← L.smoothTensorPoints_action,
    ← L.cyclicOperator_apply, hb, map_smul]

/-- Same complete g and same residue U point give exact entire residue evaluation. -/
theorem reducedKernelLift_evaluation
    (q : affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm)
    (ρ : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra; O →ₐ[A] E)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra;
      pointsMap (L.geometricDilatationStage D m).carrier ρ g = L.reducedKernelIntegralModelPoint D m hm E q) :
    letI := L.componentResidueRingAlgebra D m
    L.smoothResidueEvaluation D m ρ (L.smoothMatrixPoints D m O g) =
      coordinates (L.componentResidueRing D m) (q ≫ L.residualReducedKernelSourceInclusion D m hm) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  apply L.residueEvaluationCarrierHom_injective D m
  rw [L.smoothResidueEvaluation_carrier, L.smoothMatrixPoints_sourceCoordinates D m hm]
  have h := congrArg (coordinates (L.geometricDilatationStage D m).carrier) hg
  change coordinates _ (affineMap ρ ≫ g) =
    coordinates _ (L.residueIntegralModelPoints D m E
      (q ≫ L.residualReducedKernelSourceInclusion D m hm)) at h
  rw [coordinates_comp] at h
  exact h.trans (L.residueIntegralModelPoints_carrier D m _)

/-- The full residual action of the integral lift is the identity,
derived from the U unit criterion, not received as an action certificate. -/
theorem reducedKernelLift_residualAction
    (q : affine (A := κ) E ⟶ L.residualReducedKernelObject D m hm)
    (ρ : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra; O →ₐ[A] E)
    (g : affine (A := A) O ⟶ affine (A := A) (L.geometricDilatationStage D m).carrier)
    (hg : letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra;
      pointsMap (L.geometricDilatationStage D m).carrier ρ g = L.reducedKernelIntegralModelPoint D m hm E q)
    (s : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra O E := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    letI := L.residualModule D s
    L.changedResidualTensorEquiv D (T := E) s (L.smoothMatrixPoints D m O g) = LinearEquiv.refl E _ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A E := ((algebraMap κ E).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra O E := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A O E := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  letI := L.residualModule D s
  letI := L.residualModule_tower D s
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D s
  letI : GrpObj (Over.mk (QuadraticOrthogonal.projection
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s))) :=
      QuadraticOrthogonal.groupObject (L.residualQuadraticBasis D s) (L.residualQuadratic D s)
  have hfull := L.residualReducedKernelPoint_full D m hm (affine (A := κ) E) q s
  have h := congrArg (QuadraticOrthogonal.affinePointsMulEquiv
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s)) hfull
  let pfull : affine (A := κ) E ⟶ Over.mk (QuadraticOrthogonal.projection
      (L.residualQuadraticBasis D s) (L.residualQuadratic D s)) :=
    (q ≫ L.residualReducedKernelSourceInclusion D m hm) ≫
      L.residueQuadraticMap D m hm s
  have hcoords := QuadraticOrthogonal.affinePointsMulEquiv_coordinates
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s) pfull
  have h := hcoords.symm.trans (h.trans
    (QuadraticOrthogonal.affinePointsMulEquiv
      (L.residualQuadraticBasis D s) (L.residualQuadratic D s)).map_one)
  change QuadraticOrthogonal.represented (L.residualQuadraticBasis D s) (L.residualQuadratic D s)
    (coordinates _ ((q ≫ L.residualReducedKernelSourceInclusion D m hm) ≫
      affineMap (L.residueQuadraticCoordinates D m hm s))) = 1 at h
  have hc := congrArg (QuadraticOrthogonal.represented (T := E)
      (L.residualQuadraticBasis D s) (L.residualQuadratic D s))
    (ComponentAffine.coordinates_postcompose
      (q ≫ L.residualReducedKernelSourceInclusion D m hm)
      (L.residueQuadraticCoordinates D m hm s))
  have heval := congrArg (fun f : L.componentResidueRing D m →ₐ[κ] E =>
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D s)
        (L.residualQuadratic D s) (f.comp (L.residueQuadraticCoordinates D m hm s)))
    (L.reducedKernelLift_evaluation D m hm O q ρ g hg)
  have h := (L.residueQuadraticCoordinates_smoothLift D m hm s ρ
    (L.smoothMatrixPoints D m O g)).symm.trans (heval.trans (hc.symm.trans h))
  have hlin := congrArg (QuadraticOrthogonal.pointsOrthogonalEquiv
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s) E) h
  have hlin := hlin.trans (QuadraticOrthogonal.pointsOrthogonalEquiv
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s) E).map_one
  change (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D s) (L.residualQuadratic D s) E)
    ((QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D s) (L.residualQuadratic D s) E).symm
      (L.changedResidualOrthogonalHom D (T := E) s (L.smoothMatrixPoints D m O g))) = 1 at hlin
  have hlin := ((QuadraticOrthogonal.pointsOrthogonalEquiv
    (L.residualQuadraticBasis D s) (L.residualQuadratic D s) E).apply_symm_apply
      (L.changedResidualOrthogonalHom D (T := E) s
        (L.smoothMatrixPoints D m O g))).symm.trans hlin
  exact congrArg Subtype.val hlin
end LocalDensityMass.BasedLattice
