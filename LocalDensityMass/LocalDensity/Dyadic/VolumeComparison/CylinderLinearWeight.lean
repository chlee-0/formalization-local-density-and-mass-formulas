import QuadFormsKB.Tamagawa.Measure.Weil.GLScaling
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Recovery and relative determinant transport on one whole Cho cylinder.
The Haar weight comes from the invariant top-form evaluation. See Cho,
Theorem 3.25, and the manuscript's volume comparison. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open MeasureTheory MeasureTheory.Measure Function Set Metric TopologicalSpace
open scoped ENNReal NNReal Pointwise Matrix.GLmulVec

section LinearWeight

variable {F : Type*} [NontriviallyNormedField F] [ProperSpace F] {d : ℕ}
  [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]

/-- The change in Haar measure under the linear transition is given by
the general linear scaling law in QuadFormsKB. -/
theorem choCylinder_linearImage_weight
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]
    (hμ : μ (closedBall 0 1) = 1)
    (e : (Fin d → F) ≃L[F] (Fin d → F)) :
    μ (e '' closedBall 0 1) =
      (distribHaarChar F (Units.mk0 (LinearMap.det e.toLinearEquiv.toLinearMap)
        e.toLinearEquiv.isUnit_det'.ne_zero) : ℝ≥0∞) := by
  classical
  borelize F
  let A : Matrix (Fin d) (Fin d) F := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  have hd : A.det = LinearMap.det e.toLinearEquiv.toLinearMap :=
    LinearMap.det_toMatrix' _
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A
    (fun hz => e.toLinearEquiv.isUnit_det'.ne_zero (hd.symm.trans hz))
  have hg (v : Fin d → F) : g • v = e v :=
    LinearMap.toMatrix'_mulVec e.toLinearEquiv.toLinearMap v
  have hset : g • closedBall (0 : Fin d → F) 1 = e '' closedBall 0 1 := by
    ext v
    rw [Set.mem_smul_set, Set.mem_image]
    simp only [hg]
  have hdet : Matrix.GeneralLinearGroup.det g =
      Units.mk0 (LinearMap.det e.toLinearEquiv.toLinearMap) e.toLinearEquiv.isUnit_det'.ne_zero :=
    Units.ext hd
  letI : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hh := distribHaarChar_mul μ g (closedBall (0 : Fin d → F) 1)
  rw [hμ, mul_one, hset] at hh
  rw [← hh]
  change ((glHaarChar F (Fin d) g : ℝ≥0) : ℝ≥0∞) = _
  rw [glHaarChar_eq_of_field, hdet]

end LinearWeight

end LocalDensityMass.Manuscript.Section08
