import LocalDensityMass.Geometry.Smoothening.OrthogonalSmooth

/-! The inverse-matrix orthogonal equations at identity.
These square-zero point equivalences are a tangent formulation, not a Krull
or relative-dimension theorem. All matrices use the bilinear Gram. -/
noncomputable section
open Matrix
namespace LocalDensityMass.NaiveOrthogonal
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- The full linearized Gram equation; no diagonal-only quadratic surrogate. -/
def identityGramDerivative (G : Matrix (Fin n) (Fin n) B)
    (N : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  N.transpose * G + G * N

/-- The same derivative as a linear map, ready for the cotangent-rank comparison. -/
def identityGramDerivativeLinear (G : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B →ₗ[B] Matrix (Fin n) (Fin n) B where
  toFun := identityGramDerivative G
  map_add' N M := by
    simp only [identityGramDerivative, transpose_add, add_mul, mul_add]
    abel
  map_smul' c N := by
    simp [identityGramDerivative, transpose_smul, smul_mul, mul_smul, smul_add]

/-- The quadratic Gram remainder vanishes in a square-zero ideal. -/
theorem squareZero_identity_gram (I : Ideal B) (hI : I ^ 2 = ⊥)
    (G N : Matrix (Fin n) (Fin n) B) (hN : ∀ j k, N j k ∈ I) :
    (1 + N).transpose * G * (1 + N) = G + identityGramDerivative G N := by
  have hNt : ∀ j k, N.transpose j k ∈ I := fun j k => hN k j
  have hNG : ∀ j k, (N.transpose * G) j k ∈ I := by
    intro j k
    change ∑ l, N l j * G l k ∈ I
    exact I.sum_mem fun l _ => I.mul_mem_right _ (hN l j)
  have hz : N.transpose * G * N = 0 :=
    matrix_mul_eq_zero_of_squareZero I hI _ N hNG hN
  rw [transpose_add, transpose_one]
  dsimp [identityGramDerivative]
  calc
    (1 + N.transpose) * G * (1 + N) =
        G + (N.transpose * G + G * N) + N.transpose * G * N := by noncomm_ring
    _ = G + (N.transpose * G + G * N) := by rw [hz, add_zero]

/-- Gram preservation is equivalent to the entire linear equation. -/
theorem squareZero_identity_gram_iff (I : Ideal B) (hI : I ^ 2 = ⊥)
    (G N : Matrix (Fin n) (Fin n) B) (hN : ∀ j k, N j k ∈ I) :
    (1 + N).transpose * G * (1 + N) = G ↔ identityGramDerivative G N = 0 := by
  rw [squareZero_identity_gram I hI G N hN, add_eq_left]

/-- Linear perturbations satisfying the Gram equation in the ideal. -/
def SquareZeroIdentityTangent (H : Matrix (Fin n) (Fin n) A) (I : Ideal B) :=
  {N : Matrix (Fin n) (Fin n) B //
    (∀ j k, N j k ∈ I) ∧ identityGramDerivative (H.map (algebraMap A B)) N = 0}

/-- A tangent vector constructs both inverse matrices in the point. -/
def squareZeroIdentityPoint (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) (N : SquareZeroIdentityTangent H I) : Point H B where
  matrix := 1 + N.val
  inverse := 1 - N.val
  mul_inverse := by
    have hz := matrix_mul_eq_zero_of_squareZero I hI N.val N.val N.property.1 N.property.1
    calc
      (1 + N.val) * (1 - N.val) = 1 - N.val * N.val := by noncomm_ring
      _ = 1 := by rw [hz, sub_zero]
  inverse_mul := by
    have hz := matrix_mul_eq_zero_of_squareZero I hI N.val N.val N.property.1 N.property.1
    calc
      (1 - N.val) * (1 + N.val) = 1 - N.val * N.val := by noncomm_ring
      _ = 1 := by rw [hz, sub_zero]
  gram_eq := (squareZero_identity_gram_iff I hI _ N.val N.property.1).mpr N.property.2

/-- Identity reduction refers to the forward matrix quotient map.
The inverse matrix is forced by the two inverse laws. -/
def IdentityReductionPoint (H : Matrix (Fin n) (Fin n) A) (I : Ideal B) :=
  {x : Point H B // x.matrix.map (Ideal.Quotient.mk I) = 1}

@[simp] theorem squareZeroIdentityPoint_reduction (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) (N : SquareZeroIdentityTangent H I) :
    (squareZeroIdentityPoint H I hI N).matrix.map (Ideal.Quotient.mk I) = 1 := by
  ext j k
  change (Ideal.Quotient.mk I) ((1 : Matrix (Fin n) (Fin n) B) j k + N.val j k) = _
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (N.property.1 j k), add_zero]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (B ⧸ I) => M j k)
    (Matrix.map_one (Ideal.Quotient.mk I) (map_zero _) (map_one _))

/-- Recover the perturbation from an orthogonal point above identity. -/
def squareZeroIdentityVector (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) (x : IdentityReductionPoint H I) :
    SquareZeroIdentityTangent H I := by
  let N := x.val.matrix - 1
  have hN : ∀ j k, N j k ∈ I := by
    intro j k
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mk I) (x.val.matrix j k - (1 : Matrix (Fin n) (Fin n) B) j k) = 0
    rw [map_sub]
    have hx := congrArg (fun M : Matrix (Fin n) (Fin n) (B ⧸ I) => M j k) x.property
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) (B ⧸ I) => M j k)
      (Matrix.map_one (Ideal.Quotient.mk I) (map_zero _) (map_one _))
    change (Ideal.Quotient.mk I) (x.val.matrix j k) = _ at hx
    change (Ideal.Quotient.mk I) ((1 : Matrix (Fin n) (Fin n) B) j k) = _ at h1
    rw [hx, h1, sub_self]
  refine ⟨N, hN, (squareZero_identity_gram_iff I hI _ N hN).mp ?_⟩
  have h : 1 + N = x.val.matrix := by dsimp [N]; abel
  rw [h]
  exact x.val.gram_eq

/-- All represented orthogonal points over identity, including their
inverse coordinates, are precisely the square-zero Gram tangent vectors. -/
def squareZeroIdentityEquiv (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    SquareZeroIdentityTangent H I ≃ IdentityReductionPoint H I where
  toFun N := ⟨squareZeroIdentityPoint H I hI N, squareZeroIdentityPoint_reduction H I hI N⟩
  invFun := squareZeroIdentityVector H I hI
  left_inv N := by
    apply Subtype.ext
    change 1 + N.val - 1 = N.val
    abel
  right_inv x := by
    apply Subtype.ext
    apply Point.ext
    · change 1 + (x.val.matrix - 1) = x.val.matrix
      abel
    · have hM : 1 + (x.val.matrix - 1) = x.val.matrix := by abel
      have hy := (squareZeroIdentityPoint H I hI (squareZeroIdentityVector H I hI x)).mul_inverse
      change (1 + (x.val.matrix - 1)) * (1 - (x.val.matrix - 1)) = 1 at hy
      rw [hM] at hy
      calc
        (squareZeroIdentityPoint H I hI (squareZeroIdentityVector H I hI x)).inverse =
            (1 - (x.val.matrix - 1)) := rfl
        _ = x.val.inverse * (x.val.matrix * (1 - (x.val.matrix - 1))) := by
          rw [← mul_assoc, x.val.inverse_mul, one_mul]
        _ = x.val.inverse := by rw [hy, mul_one]

/-- The fibre is taken in the same quotient coordinate ring. -/
def identityReductionCoordinateEquiv (H : Matrix (Fin n) (Fin n) A) (I : Ideal B) :
    {f : Ring H →ₐ[A] B // (represented H f).matrix.map (Ideal.Quotient.mk I) = 1} ≃
      IdentityReductionPoint H I where
  toFun f := ⟨represented H f.val, f.property⟩
  invFun x := ⟨(represented H).symm x.val, by
    simpa only [Equiv.apply_symm_apply] using x.property⟩
  left_inv f := by
    apply Subtype.ext
    exact (represented H).symm_apply_apply f.val
  right_inv x := by
    apply Subtype.ext
    exact (represented H).apply_symm_apply x.val

/-- An explicit tangent equivalence for the represented affine scheme. -/
def squareZeroIdentityCoordinateEquiv (H : Matrix (Fin n) (Fin n) A)
    (I : Ideal B) (hI : I ^ 2 = ⊥) :
    SquareZeroIdentityTangent H I ≃
      {f : Ring H →ₐ[A] B // (represented H f).matrix.map (Ideal.Quotient.mk I) = 1} :=
  (squareZeroIdentityEquiv H I hI).trans (identityReductionCoordinateEquiv H I).symm

/-- The Gram derivative has its explicit right inverse on symmetric matrices
when the Gram and two are invertible. -/
theorem identityGramDerivative_rightInverse (G J S : Matrix (Fin n) (Fin n) B)
    (s : B) (hG : G.transpose = G) (hGJ : G * J = 1)
    (hS : S.transpose = S) (hs : s + s = 1) :
    identityGramDerivative G (s • (J * S)) = S := by
  have hGX : G * (s • (J * S)) = s • S := by
    simp [← mul_assoc, hGJ]
  have hXtG : (s • (J * S)).transpose * G = s • S := by
    have h := congrArg Matrix.transpose hGX
    simpa [transpose_mul, transpose_smul, hG, hS] using h
  change (s • (J * S)).transpose * G + G * (s • (J * S)) = S
  rw [hXtG, hGX, ← add_smul, hs, one_smul]

/-- The kernel is transported to skew matrices by multiplication by the same
Gram. No characteristic-two or residual orthogonal interpretation is made. -/
theorem identityGramDerivative_eq_zero_iff (G N : Matrix (Fin n) (Fin n) B)
    (hG : G.transpose = G) :
    identityGramDerivative G N = 0 ↔ (G * N).transpose = -(G * N) := by
  simp only [identityGramDerivative, transpose_mul, hG, add_eq_zero_iff_eq_neg]

end LocalDensityMass.NaiveOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [CharZero F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Source nondegeneracy and characteristic zero discharge both invertibility
inputs for the generic Gram derivative. No dimension witness is supplied. -/
theorem genericIdentityGramDerivative_rightInverse (S : Matrix (Fin n) (Fin n) F)
    (hS : S.transpose = S) :
    NaiveOrthogonal.identityGramDerivative (L.gram.map (algebraMap A F))
      ((2 : F)⁻¹ • ((L.gram.map (algebraMap A F))⁻¹ * S)) = S := by
  have hG : (L.gram.map (algebraMap A F)).transpose = L.gram.map (algebraMap A F) := by
    rw [← Matrix.transpose_map, L.gram_symmetric.eq]
  exact NaiveOrthogonal.identityGramDerivative_rightInverse _ _ _ _ hG
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero))
    hS (by norm_num)

end LocalDensityMass.BasedLattice
