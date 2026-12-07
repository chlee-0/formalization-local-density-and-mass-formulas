import LocalDensityMass.LocalDensity.Odd.GramTransverseProductDifferential

/-! The determinant on the strict lower and weak upper entries of the
Gram-tube product derivative at the identity of the isometry group. -/

noncomputable section

open scoped Matrix.Norms.Elementwise BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

/-- The strictly lower matrix entries are the group chart parameters. -/
abbrev Lower (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private def readEntry (H : M) : Lower n ⊕ Upper n → K
  | .inl p => H p.val.1 p.val.2
  | .inr p => H p.val.1 p.val.2

private def coordinateDirection : Lower n ⊕ Upper n → L × V
  | .inl q => (Pi.single q 1, 0)
  | .inr q => (0, Pi.single q 1)

/-- Columns are the literal coordinate vectors of the two chart factors.
Rows read all matrix entries with the strictly lower entries first. -/
def gramTubeProductDerivativeMatrix (U : M) (D : L →L[K] M) (c : Fin n → K) (T : V →L[K] V) :
    Matrix (Lower n ⊕ Upper n) (Lower n ⊕ Upper n) K :=
  fun p q =>
    readEntry (gramTubeProductDerivative 1 U D ((upperEmbedding c).comp T)
      (coordinateDirection q)) p

/-- The lower-left-direction block reads the group derivative after right
multiplication by the transverse matrix. -/
def gramTubeLowerDerivativeMatrix (U : M) (D : L →L[K] M) : Matrix (Lower n) (Lower n) K :=
  fun p q => (D (Pi.single q 1) * U) p.val.1 p.val.2

/-- The determinant of the full product derivative splits into the group
block, the row weights and the transverse change of coordinates. -/
theorem gramTubeProductDerivativeMatrix_det (U : M) (D : L →L[K] M)
    (c : Fin n → K) (T : V →L[K] V) :
    (gramTubeProductDerivativeMatrix U D c T).det =
      (gramTubeLowerDerivativeMatrix U D).det *
        (∏ p : Upper n, c p.val.1) * (LinearMap.toMatrix' T.toLinearMap).det := by
  let C : Matrix (Upper n) (Lower n) K :=
    fun p q => (D (Pi.single q 1) * U) p.val.1 p.val.2
  let B := Matrix.diagonal (fun p : Upper n => c p.val.1) * LinearMap.toMatrix' T.toLinearMap
  have hblock : gramTubeProductDerivativeMatrix U D c T =
      Matrix.fromBlocks (gramTubeLowerDerivativeMatrix U D) 0 C B := by
    ext p q
    rcases p with p | p <;> rcases q with q | q
    · simp [gramTubeProductDerivativeMatrix, gramTubeLowerDerivativeMatrix, readEntry,
        coordinateDirection, Matrix.fromBlocks_apply₁₁]
    · have h := not_le_of_gt p.property
      simp [gramTubeProductDerivativeMatrix, readEntry, coordinateDirection, Matrix.fromBlocks_apply₁₂,
        upperEntry, h]
    · change (gramTubeProductDerivative 1 U D ((upperEmbedding c).comp T)
        (Pi.single q 1, 0)) p.val.1 p.val.2 = C p q
      simp [C]
    · simp [gramTubeProductDerivativeMatrix, B, readEntry, coordinateDirection, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_mul, LinearMap.toMatrix'_apply, upperEntry, p.property]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]

/-- At zero transverse displacement, when the group chart reads back its
strictly lower coordinate directions, only the transverse determinant and
the prescribed uniformizer powers contribute. -/
theorem gramTubeProductDerivativeMatrix_det_identity (π : K)
    (s : Fin n → ℕ) (j : ℕ) (D : L →L[K] M) (T : V →L[K] V)
    (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p) :
    (gramTubeProductDerivativeMatrix (1 : M) D (fun i => π ^ (j - s i)) T).det =
      π ^ (∑ p : Upper n, (j - s p.val.1)) * (LinearMap.toMatrix' T.toLinearMap).det := by
  have h : gramTubeLowerDerivativeMatrix (1 : M) D = 1 := by
    ext p q
    rw [gramTubeLowerDerivativeMatrix, mul_one, hD]
    by_cases hpq : p = q
    · subst q
      simp
    · simp [Matrix.one_apply, Pi.single_eq_of_ne hpq, hpq]
  rw [gramTubeProductDerivativeMatrix_det, h, Matrix.det_one, one_mul, Finset.prod_pow_eq_pow_sum]

/-- The inverse normalized Gram derivative contributes a unit modulus at
the identity, leaving the product of uniformizer row weights. -/
theorem gramTubeProductDerivativeMatrix_norm_det_identity (π : K) (hπ : π ≠ 0)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖π‖ < 1)
    (hTwo : ‖(2 : K)‖ = 1) (s : Fin n → ℕ) (u : Fin n → Kˣ)
    (hu : ∀ a, ‖(u a : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (D : L →L[K] M) (T : V →L[K] V)
    (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p)
    (hT : (normalizedDerivative π s u j 0).toLinearMap.comp T.toLinearMap = LinearMap.id) :
    ‖(gramTubeProductDerivativeMatrix (1 : M) D (fun i => π ^ (j - s i)) T).det‖ =
      ‖π‖ ^ (∑ p : Upper n, (j - s p.val.1)) := by
  have hunit : ‖(LinearMap.toMatrix' (normalizedDerivative π s u j 0).toLinearMap).det‖ = 1 :=
    normalizedDerivative_norm_det π hπ hna hπnorm hTwo s u hu j hs 0 (fun _ => by simp)
  have hdet : (LinearMap.toMatrix' (normalizedDerivative π s u j 0).toLinearMap).det *
      (LinearMap.toMatrix' T.toLinearMap).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, hT, LinearMap.toMatrix'_id, Matrix.det_one]
  have hnorm := congrArg (fun x : K => ‖x‖) hdet
  rw [norm_mul, hunit, one_mul, norm_one] at hnorm
  rw [gramTubeProductDerivativeMatrix_det_identity π s j D T hD, norm_mul, norm_pow, hnorm, mul_one]

end LocalDensity.Odd.GramTransverseCoordinates
