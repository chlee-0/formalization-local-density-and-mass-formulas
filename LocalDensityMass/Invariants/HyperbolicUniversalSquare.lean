import LocalDensityMass.Invariants.HyperbolicPointTransport
import LocalDensityMass.Invariants.NaiveIsometryTransport
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! Compare the whole flat and nested extensions over every algebra. -/

noncomputable section

open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice Matrix

universe u

section MatrixExtension

variable {T U : Type u} [CommRing T] [CommRing U] {n k : ℕ}

private theorem matrixExtension_map (φ : T →+* U) (P : Matrix (Fin n) (Fin n) T) :
    (hyperbolicMatrixExtension (k := k) P).map φ =
      hyperbolicMatrixExtension (k := k) (P.map φ) := by
  simp only [hyperbolicMatrixExtension, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero,
    Matrix.map_one, map_zero, map_one]

private theorem fromBlocks_sub_zero (P : Matrix (Fin n) (Fin n) T) :
    Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) T) -
      Matrix.fromBlocks 0 0 0 1 = Matrix.fromBlocks P 0 0 0 := by
  ext i j
  cases i <;> cases j <;> simp

/-- The varying part of the matrix extension is linear. -/
private def extensionVariation (n k : ℕ) :
    Matrix (Fin n) (Fin n) T →ₗ[T] Matrix (Fin (n + 2 * k)) (Fin (n + 2 * k)) T where
  toFun P := hyperbolicMatrixExtension P - hyperbolicMatrixExtension 0
  map_add' P Q := by
    simp only [hyperbolicMatrixExtension, ← map_sub, fromBlocks_sub_zero,
      ← map_add, Matrix.fromBlocks_add, add_zero]
  map_smul' a P := by
    simp only [hyperbolicMatrixExtension, ← map_sub, fromBlocks_sub_zero,
      RingHom.id_apply, ← map_smul, Matrix.fromBlocks_smul, smul_zero]

private theorem nested_variation (P : Matrix (Fin n) (Fin n) T) :
    hyperbolicMatrixExtension (k := 1) (hyperbolicMatrixExtension (k := k) P) -
      hyperbolicMatrixExtension (k := 1)
        (hyperbolicMatrixExtension (k := k) (0 : Matrix (Fin n) (Fin n) T)) =
      ((extensionVariation (n + 2 * k) 1).comp (extensionVariation n k)) P := by
  let W := extensionVariation (T := T) (n + 2 * k) 1
  change _ = W (hyperbolicMatrixExtension (k := k) P - hyperbolicMatrixExtension 0)
  rw [map_sub]
  dsimp [W, extensionVariation]
  abel

end MatrixExtension

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin (k + 1) → ℕ)

local notation "e" => hyperbolicLastPlaneIsometry D L t
local notation "C" => LinearMap.toMatrix' (LinearEquiv.toLinearMap
  (QuadraticMap.IsometryEquiv.toLinearEquiv (hyperbolicLastPlaneIsometry D L t)))
local notation "B" => LinearMap.toMatrix' (LinearEquiv.toLinearMap
  (LinearEquiv.symm (QuadraticMap.IsometryEquiv.toLinearEquiv (hyperbolicLastPlaneIsometry D L t))))
local notation "Pfx" => multiHyperbolicSum D L (Fin.init t)
local notation "last" => (fun _ : Fin 1 => t (Fin.last k))

/-- Compare the extension matrices after any scalar change. Subtract
the constant identity blocks and extend the matrix-unit equalities linearly. -/
theorem hyperbolicLastPlane_matrixExtension_scalar
    {T : Type u} [CommRing T] [Algebra A T] (P : Matrix (Fin n) (Fin n) T) :
    let c := (C).map (algebraMap A T)
    c * hyperbolicMatrixExtension (k := k + 1) P =
      hyperbolicMatrixExtension (k := 1) (hyperbolicMatrixExtension (k := k) P) * c := by
  let c := (C).map (algebraMap A T)
  let F := extensionVariation (T := T) n (k + 1)
  let G := (extensionVariation (T := T) (n + 2 * k) 1).comp (extensionVariation n k)
  have mapped (Q : Matrix (Fin n) (Fin n) A) :
      c * hyperbolicMatrixExtension (k := k + 1) (Q.map (algebraMap A T)) =
        hyperbolicMatrixExtension (k := 1)
          (hyperbolicMatrixExtension (k := k) (Q.map (algebraMap A T))) * c := by
    simpa only [Matrix.map_mul, matrixExtension_map] using
      congrArg (fun X => X.map (algebraMap A T)) (hyperbolicLastPlane_matrixExtension D L t Q)
  have hzero :
      c * hyperbolicMatrixExtension (k := k + 1) (0 : Matrix (Fin n) (Fin n) T) =
        hyperbolicMatrixExtension (k := 1)
          (hyperbolicMatrixExtension (k := k) (0 : Matrix (Fin n) (Fin n) T)) * c := by
    simpa only [Matrix.map_zero, map_zero] using mapped 0
  let b := Matrix.stdBasis T (Fin n) (Fin n)
  have unit (q : Fin n × Fin n) : c * F (b q) = G (b q) * c := by
    rcases q with ⟨i, j⟩
    change c * (hyperbolicMatrixExtension (k := k + 1) (b (i, j)) -
      hyperbolicMatrixExtension 0) = G (b (i, j)) * c
    rw [show G (b (i, j)) = _ from (nested_variation (k := k) (b (i, j))).symm,
      Matrix.mul_sub, Matrix.sub_mul, hzero]
    have hij := mapped (Matrix.single i j (1 : A))
    rw [Matrix.stdBasis_eq_single]
    rw [Matrix.map_single, map_one] at hij
    rw [hij]
  have variation : c * F P = G P * c := by
    rw [← b.sum_repr P]
    simp only [map_sum, LinearMap.map_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, unit]
  change c * (hyperbolicMatrixExtension (k := k + 1) P -
    hyperbolicMatrixExtension 0) = G P * c at variation
  rw [show G P = _ from (nested_variation (k := k) P).symm,
    Matrix.mul_sub, Matrix.sub_mul, hzero] at variation
  have recovered := congrArg
    (fun X => X + hyperbolicMatrixExtension (k := 1)
      (hyperbolicMatrixExtension (k := k) (0 : Matrix (Fin n) (Fin n) T)) * c) variation
  simpa only [sub_add_cancel] using recovered

/-- The whole point transports along the same square, on both arrays. -/
theorem hyperbolicLastPlane_pointExtension_scalar
    {T : Type u} [CommRing T] [Algebra A T] (p : NaiveOrthogonal.Point L.gram T) :
    integralIsometry_naivePoint (e) (L.hyperbolicNaivePoint D t p) =
      (Pfx).hyperbolicNaivePoint D last (L.hyperbolicNaivePoint D (Fin.init t) p) := by
  let c := (C).map (algebraMap A T)
  let b := (B).map (algebraMap A T)
  have hinv : c * b = 1 := by
    have hc : (e).toLinearEquiv.toLinearMap.comp (e).toLinearEquiv.symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact (e).toLinearEquiv.apply_symm_apply x
    have ha : C * B = 1 := by
      rw [← LinearMap.toMatrix'_comp, hc, LinearMap.toMatrix'_id]
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (fun X => X.map (algebraMap A T)) ha
  have conjugation (Q : Matrix (Fin n) (Fin n) T) :
      c * hyperbolicMatrixExtension (k := k + 1) Q * b =
        hyperbolicMatrixExtension (k := 1) (hyperbolicMatrixExtension (k := k) Q) := by
    rw [show c * hyperbolicMatrixExtension (k := k + 1) Q = _
      from hyperbolicLastPlane_matrixExtension_scalar D L t Q,
      Matrix.mul_assoc, hinv, Matrix.mul_one]
  apply NaiveOrthogonal.Point.ext
  · exact conjugation p.matrix
  · exact conjugation p.inverse

/-- The two composites give the same coordinate map on the full universal point, including both stored arrays. -/
theorem hyperbolicLastPlane_universalSquare :
    let p := NaiveOrthogonal.represented L.gram (AlgHom.id A (NaiveOrthogonal.Ring L.gram))
    let flat := L.hyperbolicNaivePoint D t p
    let nested := (Pfx).hyperbolicNaivePoint D last
      (L.hyperbolicNaivePoint D (Fin.init t) p)
    (NaiveOrthogonal.lift (multiHyperbolicSum D L t).gram flat).comp
      (integralIsometry_naiveCoordinates (e)) =
        NaiveOrthogonal.lift (multiHyperbolicSum D Pfx last).gram nested := by
  dsimp only
  apply (NaiveOrthogonal.represented _).injective
  rw [integralIsometry_naiveCoordinates_represented, NaiveOrthogonal.represented_lift,
    NaiveOrthogonal.represented_lift]
  exact hyperbolicLastPlane_pointExtension_scalar D L t _

end LocalDensityMass.Manuscript.Section07
