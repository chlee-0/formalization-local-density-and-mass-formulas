import LocalDensityMass.Geometry.Smoothening.QuadraticDualNumberTangent

/-! Quadratic defect corrections.
The triangular representative retains diagonal equations without dividing by two.
This module alone does not assert smoothness of the represented coordinate ring. -/
noncomputable section
open Matrix Module
namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q : QuadraticForm B V)

/-- The correction uses the polar matrix and every triangular
quadratic coefficient, including the diagonal. -/
def quadraticDefectCorrection (E : QuadraticForm B V) : Matrix (Fin r) (Fin r) B :=
  (LinearMap.BilinForm.toMatrix b Q.polarBilin)⁻¹ *
    LinearMap.BilinForm.toMatrix b (E.toBilin b)

/-- The same full derivative has a right inverse on all quadratic forms. -/
theorem quadraticDefectCorrection_spec
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)
    (E : QuadraticForm B V) :
    identityQuadraticDerivativeForm b Q (quadraticDefectCorrection b Q E) = E := by
  have h : LinearMap.BilinForm.compRight Q.polarBilin
      (Matrix.toLin b b (quadraticDefectCorrection b Q E)) = E.toBilin b := by
    apply (LinearMap.BilinForm.toMatrix b).injective
    rw [LinearMap.BilinForm.toMatrix_compRight, LinearMap.toMatrix_toLin]
    change _ * (_⁻¹ * _) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mul]
  change (LinearMap.BilinForm.compRight Q.polarBilin
    (Matrix.toLin b b (quadraticDefectCorrection b Q E))).toQuadraticMap = E
  rw [h, QuadraticMap.toQuadraticMap_toBilin]

/-- Ideal-valued quadratic defects have ideal-valued triangular coefficients. -/
theorem quadraticDefect_toBilin_mem (I : Ideal B) (E : QuadraticForm B V)
    (hE : ∀ x, E x ∈ I) (i j : Fin r) :
    LinearMap.BilinForm.toMatrix b (E.toBilin b) i j ∈ I := by
  rw [LinearMap.BilinForm.toMatrix_apply, QuadraticMap.toBilin_apply]
  split_ifs
  · exact hE _
  · exact I.sub_mem (I.sub_mem (hE _) (hE _)) (hE _)
  · exact I.zero_mem

/-- Multiplication by the inverse polar matrix preserves the ideal. -/
theorem quadraticDefectCorrection_mem (I : Ideal B) (E : QuadraticForm B V)
    (hE : ∀ x, E x ∈ I) (i j : Fin r) : quadraticDefectCorrection b Q E i j ∈ I :=
  NaiveOrthogonal.matrix_mul_mem_right I _ _ (quadraticDefect_toBilin_mem b I E hE) i j

/-- The correction reduces to the literal identity matrix on the whole quotient. -/
theorem quadraticDefectCorrection_reduction (I : Ideal B) (E : QuadraticForm B V)
    (hE : ∀ x, E x ∈ I) :
    (1 - quadraticDefectCorrection b Q E).map (Ideal.Quotient.mk I) = 1 := by
  have hz : (quadraticDefectCorrection b Q E).map (Ideal.Quotient.mk I) = 0 := by
    apply Matrix.ext
    intro i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (quadraticDefectCorrection_mem b Q I E hE i j)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hz, sub_zero]

/-- Both inverse matrices are retained over square-zero ideals, including zero rings. -/
theorem quadraticDefectCorrection_inverse (I : Ideal B) (hI : I ^ 2 = ⊥)
    (E : QuadraticForm B V) (hE : ∀ x, E x ∈ I) :
    (1 - quadraticDefectCorrection b Q E) * (1 + quadraticDefectCorrection b Q E) = 1 ∧
    (1 + quadraticDefectCorrection b Q E) * (1 - quadraticDefectCorrection b Q E) = 1 := by
  let N := quadraticDefectCorrection b Q E
  have hN : ∀ i j, N i j ∈ I := quadraticDefectCorrection_mem b Q I E hE
  have hNN : N * N = 0 := NaiveOrthogonal.matrix_mul_eq_zero_of_squareZero I hI N N hN hN
  constructor
  · change (1-N)*(1+N)=1
    calc
      (1-N)*(1+N) = 1-N*N := by noncomm_ring
      _ = 1 := by rw [hNN, sub_zero]
  · change (1+N)*(1-N)=1
    calc
      (1+N)*(1-N) = 1-N*N := by noncomm_ring
      _ = 1 := by rw [hNN, sub_zero]

/-- Exact ALL-vector correction of an ideal-valued quadratic defect. No inverse
of two, characteristic/reducedness/nonzero-ring condition or omitted diagonal. -/
theorem squareZero_quadraticDefectCorrection (I : Ideal B) (hI : I ^ 2 = ⊥)
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)
    (E : QuadraticForm B V) (hE : ∀ x, E x ∈ I) (x : V) :
    Q (Matrix.toLin b b (1 - quadraticDefectCorrection b Q E) x) = Q x - E x := by
  let N := quadraticDefectCorrection b Q E
  have hN : ∀ i j, (-N) i j ∈ I := fun i j => I.neg_mem (quadraticDefectCorrection_mem b Q I E hE i j)
  have he : Q.polarBilin x (Matrix.toLin b b N x) = E x :=
    congrArg (fun q : QuadraticForm B V => q x) (quadraticDefectCorrection_spec b Q hQ E)
  have hm : 1 - N = 1 + -N := sub_eq_add_neg _ _
  change Q (Matrix.toLin b b (1-N) x) = _
  rw [hm, squareZero_identity_quadratic b Q I hI (-N) hN, map_neg, LinearMap.neg_apply,
    map_neg, he, ← sub_eq_add_neg]
end LocalDensityMass.QuadraticOrthogonal

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M T : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [CommRing T] [Algebra A T] {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- The same polar matrix base changes entry by entry over every coefficient algebra. -/
theorem scalar_polar_matrix :
    LinearMap.BilinForm.toMatrix (b.baseChange T) (ScalarExtension.quadratic (T := T) Q).polarBilin =
      (LinearMap.BilinForm.toMatrix b Q.polarBilin).map (algebraMap A T) := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.BilinForm.toMatrix_apply, ScalarExtension.quadratic_polar]
  simp only [Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul,
    Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, mul_one, Algebra.smul_def]

/-- A unit polar determinant stays a unit on all receiving algebras,
including nilpotent and zero tests, without a receiving nondegeneracy premise. -/
theorem scalar_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    IsUnit (LinearMap.BilinForm.toMatrix (b.baseChange T)
      (ScalarExtension.quadratic (T := T) Q).polarBilin).det := by
  rw [scalar_polar_matrix b Q]
  have hd : algebraMap A T (LinearMap.BilinForm.toMatrix b Q.polarBilin).det =
      ((LinearMap.BilinForm.toMatrix b Q.polarBilin).map (algebraMap A T)).det :=
    RingHom.map_det (algebraMap A T) _
  exact hd ▸ hQ.map (algebraMap A T)
end LocalDensityMass.QuadraticOrthogonal
