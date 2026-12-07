import LocalDensityMass.Invariants.HyperbolicSchemeTransport
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTensorActionBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointEvaluation

/-! Transport of the norm and residue actions under an integral isometry. -/

noncomputable section

open CategoryTheory IsLocalRing
open scoped Matrix TensorProduct

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice AffineEtaleReduction

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
  {n m : ℕ} {L : BasedLattice A F n} {M : BasedLattice A F m}
  (D : DyadicBase A κ) (e : L.IntegralIsometry M)

local notation "SR(" K ", " j ")" => GroupAlgebra.carrier (BasedLattice.geometricDilatationStage K D j)

/-- Pulling back the stage point gives integral conjugation on both arrays. -/
theorem integralIsometry_stageUniversalPoint (j k : ℕ)
    (hj : L.geometricDilatationStage_identityDefect D 0 ≤ j) :
    NaiveOrthogonal.Point.mapHom M.gram
      (coordinates SR(M, k) (integralIsometry_stageHom D L e j k hj))
      (M.universalPoint D k) =
        integralIsometry_naivePoint e (L.universalPoint D j) := by
  let φ := coordinates SR(M, k) (integralIsometry_stageHom D L e j k hj)
  have h : φ.comp (M.geometricDilatationSourceCoordinateMap D k) =
      (L.geometricDilatationSourceCoordinateMap D j).comp
        (integralIsometry_naiveCoordinates e) := by
    apply (coordinatesEquiv (A := A) (T := SR(L, j)) (NaiveOrthogonal.Ring M.gram)).symm.injective
    change affineMap _ = affineMap _
    rw [affineMap_comp, affineMap_comp]
    dsimp only [φ]
    rw [affineMap_coordinates]
    exact integralIsometry_stageHom_comparison D L e j k hj
  change NaiveOrthogonal.Point.mapHom M.gram φ (M.universalPoint D k) = _
  rw [M.universalPoint_map, h, integralIsometry_naiveCoordinates_represented] <;> rfl

section Norm

variable {S : Type u} [CommRing S] [Algebra A S]

private theorem scalar_matrix_mulVec (f : (Fin n → A) →ₗ[A] (Fin m → A)) (x : Fin n → A) :
    f.toMatrix'.map (algebraMap A S) *ᵥ (fun j => algebraMap A S (x j)) =
      fun j => algebraMap A S (f x j) := by
  have h : (fun j => algebraMap A S ((f.toMatrix' *ᵥ x) j)) =
      f.toMatrix'.map (algebraMap A S) *ᵥ (fun j => algebraMap A S (x j)) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h.symm

private theorem integralIsometry_normEquiv_coordinates (i : ℕ)
    (w : S ⊗[A] L.normLattice D.uniformizer i) :
    M.scalarSubmoduleMap _ ((e.normEquiv D.uniformizer i).baseChange A S _ _ w) =
      e.toLinearEquiv.toLinearMap.toMatrix'.map (algebraMap A S) *ᵥ
        L.scalarSubmoduleMap _ w := by
  refine TensorProduct.inductionOn w ?_ ?_
  · intro a x
    rw [LinearEquiv.baseChange_tmul, M.scalarSubmoduleMap_tmul, L.scalarSubmoduleMap_tmul]
    let c := e.toLinearEquiv.toLinearMap.toMatrix'.map (algebraMap A S)
    change (fun j => algebraMap A S (e.toLinearEquiv x.val j) * a) =
      c *ᵥ (fun j => algebraMap A S (x.val j) * a)
    calc
      _ = a • (fun j => algebraMap A S (e.toLinearEquiv x.val j)) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
      _ = a • (c *ᵥ (fun j => algebraMap A S (x.val j))) :=
        congrArg (a • ·) (scalar_matrix_mulVec e.toLinearEquiv.toLinearMap x.val).symm
      _ = _ := by
        rw [← Matrix.mulVec_smul]
        congr 1
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  · intro x y h_x h_y
    simp only [map_add, Matrix.mulVec_add, h_x, h_y]

/-- Conjugation of the smooth matrix point intertwines the whole norm action. -/
theorem integralIsometry_smoothNormAction (i : ℕ) [Algebra.Smooth A S]
    (p : NaiveOrthogonal.Point L.gram S) (w : S ⊗[A] L.normLattice D.uniformizer i) :
    M.smoothPointNormTensorEquiv D i (integralIsometry_naivePoint e p)
        ((e.normEquiv D.uniformizer i).baseChange A S _ _ w) =
      (e.normEquiv D.uniformizer i).baseChange A S _ _
        (L.smoothPointNormTensorEquiv D i p w) := by
  letI : Module.Flat A S := Algebra.Smooth.flat A S
  apply M.scalarSubmoduleMap_injective (M.normLattice D.uniformizer i)
  rw [(M.smoothPointNormTensorEquiv_coordinates D i _ _).1,
    integralIsometry_normEquiv_coordinates D e,
    integralIsometry_normEquiv_coordinates D e,
    (L.smoothPointNormTensorEquiv_coordinates D i p w).1]
  let f := e.toLinearEquiv
  let c := f.toLinearMap.toMatrix'.map (algebraMap A S)
  let b := f.symm.toLinearMap.toMatrix'.map (algebraMap A S)
  let v := L.scalarSubmoduleMap _ w
  change (c * p.matrix * b) *ᵥ (c *ᵥ v) = c *ᵥ (p.matrix *ᵥ v)
  have h : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact f.symm_apply_apply x
  have hbc : b * c = 1 := by
    dsimp only [b, c]
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ b c, hbc, Matrix.mul_one]

end Norm

section Residue

attribute [local instance] originalResidualModule originalResidualTower

variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- The base-changed residual isometry commutes with the literal norm quotient. -/
theorem integralIsometry_residueProjection (i : ℕ) (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (e.residualEquiv D i).baseChange κ T _ _ (L.residueTensorProjection D i w) =
      M.residueTensorProjection D i ((e.normEquiv D.uniformizer i).baseChange A T _ _ w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  refine TensorProduct.inductionOn w ?_ ?_
  · intro a x
    rw [L.residueTensorProjection_tmul, LinearEquiv.baseChange_tmul,
      e.residualEquiv_mk, LinearEquiv.baseChange_tmul, M.residueTensorProjection_tmul]
  · intro x y h_x h_y
    simp only [map_add, h_x, h_y]

variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [Algebra S T] [IsScalarTower A S T]

/-- The same conjugation intertwines the quotient actions over every receiving algebra. -/
theorem integralIsometry_receivingResidualAction (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram S) (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    M.changedResidualTensorEquiv D i (integralIsometry_naivePoint e p)
        ((e.residualEquiv D i).baseChange κ T _ _ z) =
      (e.residualEquiv D i).baseChange κ T _ _ (L.changedResidualTensorEquiv D i p z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨w, rfl⟩ := L.residueTensorProjection_surjective D i z
  have hnorm :
      M.changedNormTensorEquiv D i (integralIsometry_naivePoint e p)
          ((e.normEquiv D.uniformizer i).baseChange A T _ _ w) =
        (e.normEquiv D.uniformizer i).baseChange A T _ _ (L.changedNormTensorEquiv D i p w) := by
    exact TensorActionScalarChange.action_projection (e.normEquiv D.uniformizer i).toLinearMap
      (L.smoothPointNormTensorEquiv D i p)
      (M.smoothPointNormTensorEquiv D i (integralIsometry_naivePoint e p))
      (integralIsometry_smoothNormAction D e i p) w
  rw [integralIsometry_residueProjection D e, M.changedResidualTensorEquiv_projection, hnorm,
    L.changedResidualTensorEquiv_projection, integralIsometry_residueProjection D e]

end Residue

end LocalDensityMass.Manuscript.Section07
