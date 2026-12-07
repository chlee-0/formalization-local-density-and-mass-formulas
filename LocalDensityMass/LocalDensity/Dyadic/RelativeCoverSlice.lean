import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMixedChart
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! The signed determinant of the inverse mixed derivative and the
zero slice used in `eq:smooth-model-density`. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise Topology

namespace LocalDensityMass.Manuscript.Section08

section Slice

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "V" => (BasedLattice.GramUpperIndex n → K)

local instance relativeSliceMatrixUltrametric : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))

/-- The zero slice of the derivative ball gives the tangent set for a
mixed chart. -/
def relativeGramTangentSlice (D : M ≃L[K] W × V) (t : ℝ) : Set W :=
  (fun w => (w, (0 : V))) ⁻¹' (D '' closedBall 0 t)

private theorem derivativeImage_eq_preimage (D : M ≃L[K] W × V) (t : ℝ) :
    D '' closedBall 0 t = D.symm ⁻¹' closedBall 0 t := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_preimage, D.symm_apply_apply] using hx
  · intro hz
    exact ⟨D.symm z, hz, D.apply_symm_apply z⟩

/-- The slice is closed in the tangent coordinates. -/
theorem relativeGramTangentSlice_isClosed (D : M ≃L[K] W × V) (t : ℝ) :
    IsClosed (relativeGramTangentSlice D t) := by
  unfold relativeGramTangentSlice
  rw [derivativeImage_eq_preimage]
  exact (isClosed_closedBall.preimage D.symm.continuous).preimage
    (continuous_id.prodMk continuous_const)

private theorem ball_norm_add {F : Type*} [SeminormedAddCommGroup F] [IsUltrametricDist F]
    (x y : F) {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

private theorem ball_norm_sub {F : Type*} [SeminormedAddCommGroup F] [IsUltrametricDist F]
    (x y : F) {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x - y‖ ≤ t := by
  rw [sub_eq_add_neg]
  exact ball_norm_add x (-y) hx (by simpa only [norm_neg] using hy)

/-- Once the normal axis is in the derivative ball, membership in the
derivative image over that axis is precisely membership in the zero slice. -/
theorem relativeGramDerivativeImage_rectangle (D : M ≃L[K] W × V) {t : ℝ} (ht : 0 < t)
    (w : W) (v : V) (hv : (0, v) ∈ D '' closedBall 0 t) :
    (w, v) ∈ D '' closedBall 0 t ↔ w ∈ relativeGramTangentSlice D t := by
  unfold relativeGramTangentSlice
  rw [derivativeImage_eq_preimage] at hv ⊢
  change D.symm (w, v) ∈ closedBall 0 t ↔ D.symm (w, 0) ∈ closedBall 0 t
  simp only [mem_preimage, mem_closedBall, dist_zero_right] at hv ⊢
  constructor
  · intro hw
    have hsub : (w, v) - (0, v) = (w, 0) := by simp
    rw [← hsub, map_sub]
    exact @ball_norm_sub M inferInstance relativeSliceMatrixUltrametric
      (D.symm (w, v)) (D.symm (0, v)) t hw hv
  · intro hw
    have hadd : (w, (0 : V)) + (0, v) = (w, v) := by simp
    rw [← hadd, map_add]
    exact @ball_norm_add M inferInstance relativeSliceMatrixUltrametric
      (D.symm (w, 0)) (D.symm (0, v)) t hw hv

end Slice

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "V" => (Upper → K)

private def ambientBasis : Module.Basis (Fin (orthogonalDimension n) ⊕ Upper) K M :=
  (Matrix.stdBasis K (Fin n) (Fin n)).reindex (relativeGramEntryOrder n).symm

private def productBasis : Module.Basis (Fin (orthogonalDimension n) ⊕ Upper) K (W × V) :=
  (Pi.basisFun K (Fin (orthogonalDimension n))).prod (Pi.basisFun K Upper)

/-- The coefficient is the determinant of the inverse mixed derivative in
the ambient basis, viewed as a unit of the field. -/
def relativeGramMixedCoefficient (D : M ≃L[K] W × V) : Kˣ :=
  ((ambientBasis (K := K) (n := n)).isUnit_det
    ((productBasis (K := K) (n := n)).map D.symm.toLinearEquiv)).unit

/-- The determinant has the columns and entry order of the Gram
relative-form chart. -/
theorem relativeGramMixedCoefficient_eq (D : M ≃L[K] W × V) :
    (relativeGramMixedCoefficient D : K) =
      ((Matrix.stdBasis K (Fin n) (Fin n)).reindex (relativeGramEntryOrder n).symm).det
        (fun p => D.symm
          (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p)) := by
  unfold relativeGramMixedCoefficient
  rw [IsUnit.unit_spec]
  change (ambientBasis (K := K) (n := n)).det
    (fun p => D.symm (productBasis (K := K) (n := n) p)) = _
  congr 1
  funext p
  cases p <;> simp [productBasis, Module.Basis.prod_apply, Pi.basisFun_apply]

end LocalDensityMass.Manuscript.Section08
