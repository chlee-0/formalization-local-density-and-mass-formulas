import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Source lem3b integral block extraction. The normalized
E/Z/Y equations derive both inverse matrices and h isometry.
No inverse of two, block-selection or rank-decrease certificate is used. -/
noncomputable section
namespace LocalDensityMass.WallBlock
open Matrix
universe u
variable {A : Type u} [CommRing A] {n j : ℕ}

/-- Source eq3f, integral block factor. -/
def factor (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) : Matrix (Fin n) (Fin n) A := 1-Z*E⁻¹*Y

/-- Source eq3f, transpose-inverse factor. -/
def inverse (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) : Matrix (Fin n) (Fin n) A := 1-Z*(E⁻¹).transpose*Y

/-- Both normalized matrix inverse laws. -/
theorem normalized_inverse (E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    E⁻¹*E=1 ∧ E*E⁻¹=1 := ⟨Matrix.nonsing_inv_mul E hE, Matrix.mul_nonsing_inv E hE⟩

/-- Literal middle matrix in the first inverse cancellation. -/
theorem middle_forward (E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    E⁻¹*(E+E.transpose)*(E⁻¹).transpose = (E⁻¹).transpose+E⁻¹ := by
  have hT : E.transpose*(E⁻¹).transpose=1 := by
    rw [← Matrix.transpose_mul, (normalized_inverse E hE).1, Matrix.transpose_one]
  rw [Matrix.mul_add, Matrix.add_mul]
  rw [(normalized_inverse E hE).1, Matrix.one_mul, Matrix.mul_assoc, hT, Matrix.mul_one]

/-- Literal middle matrix in the reverse inverse cancellation. -/
theorem middle_reverse (E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    (E⁻¹).transpose*(E+E.transpose)*E⁻¹ = (E⁻¹).transpose+E⁻¹ := by
  have hT : (E⁻¹).transpose*E.transpose=1 := by
    rw [← Matrix.transpose_mul, (normalized_inverse E hE).2, Matrix.transpose_one]
  rw [Matrix.mul_add, Matrix.add_mul]
  rw [Matrix.mul_assoc, (normalized_inverse E hE).2, Matrix.mul_one, hT, Matrix.one_mul]

/-- Entire rectangular-product cancellation, with the paper’s exact order. -/
theorem product_forward (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hE : IsUnit E.det) (hYZ : Y*Z=E+E.transpose) :
    (Z*E⁻¹*Y)*(Z*(E⁻¹).transpose*Y) = Z*E⁻¹*Y+Z*(E⁻¹).transpose*Y := by
  calc
    _ = Z*(E⁻¹*(Y*Z)*(E⁻¹).transpose)*Y := by simp only [Matrix.mul_assoc]
    _ = Z*((E⁻¹).transpose+E⁻¹)*Y := by rw [hYZ, middle_forward E hE]
    _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul]; exact add_comm _ _

/-- Both factors are mutually inverse over the integral ring. -/
theorem factor_mul_inverse (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hE : IsUnit E.det) (hYZ : Y*Z=E+E.transpose) :
    factor Z E Y * inverse Z E Y = 1 := by
  dsimp [factor, inverse]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [product_forward Z E Y hE hYZ]
  abel

/-- Reverse factor multiplication, without commutativity of matrices. -/
theorem inverse_mul_factor (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hE : IsUnit E.det) (hYZ : Y*Z=E+E.transpose) :
    inverse Z E Y * factor Z E Y = 1 := by
  have hp : (Z*(E⁻¹).transpose*Y)*(Z*E⁻¹*Y)=Z*E⁻¹*Y+Z*(E⁻¹).transpose*Y := by
    calc
      _ = Z*((E⁻¹).transpose*(Y*Z)*E⁻¹)*Y := by simp only [Matrix.mul_assoc]
      _ = Z*((E⁻¹).transpose+E⁻¹)*Y := by rw [hYZ, middle_reverse E hE]
      _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul]; exact add_comm _ _
  dsimp [factor, inverse]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [hp]
  abel

/-- Source eq3e transpose, retaining the same scalar a and whole Gram. -/
theorem transpose_scaled (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (hH : H.IsSymm) (hZY : Z.transpose*H=a • Y) : H*Z=a • Y.transpose := by
  have h := congrArg Matrix.transpose hZY
  simpa only [Matrix.transpose_mul, hH.eq, Matrix.transpose_transpose, Matrix.transpose_smul] using h

/-- Entire source transpose-Gram equation, before cancelling either factor. -/
theorem factor_transpose_gram (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hH : H.IsSymm) (hZY : Z.transpose*H=a • Y) :
    (factor Z E Y).transpose*H=H*inverse Z E Y := by
  calc
    _ = H-Y.transpose*(E⁻¹).transpose*(Z.transpose*H) := by
      simp only [factor, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = H-a • (Y.transpose*(E⁻¹).transpose*Y) := by rw [hZY, Matrix.mul_smul]
    _ = H*inverse Z E Y := by
      rw [inverse, Matrix.mul_sub, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_scaled H a Z Y hH hZY, Matrix.smul_mul, Matrix.smul_mul]

/-- Source lem3b h isometry, with both inverse laws derived from E/Z/Y. -/
theorem factor_gram (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hH : H.IsSymm) (hE : IsUnit E.det)
    (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y) :
    (factor Z E Y).transpose*H*factor Z E Y=H := by
  rw [factor_transpose_gram H a Z E Y hH hZY, Matrix.mul_assoc,
    inverse_mul_factor Z E Y hE hYZ, Matrix.mul_one]

/-- Represented h integral matrix point, not a supplied
isometry or group hypothesis. Works for zero block size and arbitrary a. -/
def point (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hH : H.IsSymm) (hE : IsUnit E.det)
    (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y) : NaiveOrthogonal.Point H A where
  matrix := factor Z E Y
  inverse := inverse Z E Y
  mul_inverse := factor_mul_inverse Z E Y hE hYZ
  inverse_mul := inverse_mul_factor Z E Y hE hYZ
  gram_eq := by
    simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using factor_gram H a Z E Y hH hE hYZ hZY
/-- Wall block coefficients from the given image lifts. -/
def coefficients (H : Matrix (Fin n) (Fin n) A)
    (Z W : Matrix (Fin n) (Fin j) A) : Matrix (Fin j) (Fin j) A := Z.transpose*H*W

/-- Source eq3b on the entire image matrix, derived from h isometry. -/
theorem image_gram (H g : Matrix (Fin n) (Fin n) A)
    (hg : g.transpose*H*g=H) :
    (1-g).transpose*H*(1-g)=(1-g).transpose*H+H*(1-g) := by
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  rw [hg]
  abel

/-- Whole block Wall symmetry. No polar-two division occurs. -/
theorem coefficients_symmetry (H g : Matrix (Fin n) (Fin n) A)
    (W : Matrix (Fin n) (Fin j) A) (hH : H.IsSymm) (hg : g.transpose*H*g=H) :
    coefficients H ((1-g)*W) W + (coefficients H ((1-g)*W) W).transpose =
      ((1-g)*W).transpose*H*((1-g)*W) := by
  dsimp [coefficients]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
  have hm := congrArg (fun B => W.transpose*B*W) (image_gram H g hg)
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using hm.symm

/-- Scalar maps preserve the normalized inverse because E is a unit.
No general commutation of nonsingular inverse with noninjective maps is assumed. -/
theorem inverse_map {T : Type u} [CommRing T] (φ : A →+* T)
    (E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    (E⁻¹).map φ=(E.map φ)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  have h := congrArg (fun B => B.map φ) (normalized_inverse E hE).1
  simpa only [Matrix.map_mul, Matrix.map_one φ (map_zero φ) (map_one φ)] using h

/-- Every scalar coefficient of the factor is preserved. -/
theorem factor_map {T : Type u} [CommRing T] (φ : A →+* T)
    (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hE : IsUnit E.det) :
    (factor Z E Y).map φ=factor (Z.map φ) (E.map φ) (Y.map φ) := by
  simp only [factor, Matrix.map_sub φ (map_sub φ), Matrix.map_one φ (map_zero φ) (map_one φ),
    Matrix.map_mul, inverse_map φ E hE]

/-- Every scalar coefficient of the source inverse factor is preserved. -/
theorem inverse_factor_map {T : Type u} [CommRing T] (φ : A →+* T)
    (Z : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hE : IsUnit E.det) :
    (inverse Z E Y).map φ=inverse (Z.map φ) (E.map φ) (Y.map φ) := by
  dsimp [inverse]
  rw [Matrix.map_sub φ (map_sub φ), Matrix.map_one φ (map_zero φ) (map_one φ),
    Matrix.map_mul, Matrix.map_mul]
  have ht : ((E⁻¹).transpose).map φ = ((E⁻¹).map φ).transpose := rfl
  rw [ht, inverse_map φ E hE]

/-- Zero block extraction is the identity, not a positive-rank exception. -/
theorem factor_zero (Z : Matrix (Fin n) (Fin 0) A) (E : Matrix (Fin 0) (Fin 0) A)
    (Y : Matrix (Fin 0) (Fin n) A) : factor Z E Y=1 := by
  simp [factor]

/-- Both zero block coordinates are identity. -/
theorem inverse_zero (Z : Matrix (Fin n) (Fin 0) A) (E : Matrix (Fin 0) (Fin 0) A)
    (Y : Matrix (Fin 0) (Fin n) A) : inverse Z E Y=1 := by
  simp [inverse]

section FieldFormula
variable {K : Type u} [Field K]
/-- Inverse of the full nonzero-scaled Wall coefficient matrix. -/
theorem scaled_inverse (a : K) (ha : a ≠ 0) (E : Matrix (Fin j) (Fin j) K)
    (hE : IsUnit E.det) : (a • E)⁻¹=a⁻¹ • E⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (normalized_inverse E hE).1,
    inv_mul_cancel₀ ha, one_smul]

/-- Source eq3f unnormalized C-inverse expression is the same whole factor. -/
theorem factor_full_coefficients (H : Matrix (Fin n) (Fin n) K) (a : K) (ha : a ≠ 0)
    (Z : Matrix (Fin n) (Fin j) K) (E : Matrix (Fin j) (Fin j) K)
    (Y : Matrix (Fin j) (Fin n) K) (hE : IsUnit E.det)
    (hZY : Z.transpose*H=a • Y) :
    factor Z E Y=1-Z*(a • E)⁻¹*Z.transpose*H := by
  rw [Matrix.mul_assoc, hZY, scaled_inverse a ha E hE]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rfl
end FieldFormula

variable [IsDomain A]

/-- Source eq3e YZ equation is derived from g, full integral image lifts,
C=aE and Z-transpose H=aY. Only the nonzero scale is cancelled. -/
theorem normalized_equation (H g : Matrix (Fin n) (Fin n) A) (a : A) (ha : a ≠ 0)
    (W : Matrix (Fin n) (Fin j) A) (E : Matrix (Fin j) (Fin j) A)
    (Y : Matrix (Fin j) (Fin n) A) (hH : H.IsSymm) (hg : g.transpose*H*g=H)
    (hC : coefficients H ((1-g)*W) W=a • E)
    (hZY : ((1-g)*W).transpose*H=a • Y) : Y*((1-g)*W)=E+E.transpose := by
  have hm := coefficients_symmetry H g W hH hg
  rw [hC, Matrix.transpose_smul, ← smul_add, ← Matrix.mul_assoc, hZY, Matrix.smul_mul] at hm
  rw [Matrix.smul_mul, Matrix.mul_assoc] at hm
  ext r c
  have he := congrArg (fun B : Matrix (Fin j) (Fin j) A => B r c) hm
  exact (mul_left_cancel₀ ha (by exact he)).symm

/-- The integral Wall block constructs a full h matrix point;
normalized YZ is proved internally, not supplied as a separate certificate. -/
def imagePoint (H : Matrix (Fin n) (Fin n) A) (a : A) (ha : a ≠ 0)
    (g : NaiveOrthogonal.Point H A) (W : Matrix (Fin n) (Fin j) A)
    (E : Matrix (Fin j) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (hH : H.IsSymm) (hE : IsUnit E.det)
    (hC : coefficients H ((1-g.matrix)*W) W=a • E)
    (hZY : ((1-g.matrix)*W).transpose*H=a • Y) : NaiveOrthogonal.Point H A :=
  point H a ((1-g.matrix)*W) E Y hH hE
    (normalized_equation H g.matrix a ha W E Y hH (by
      simpa only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using g.gram_eq) hC hZY) hZY
end LocalDensityMass.WallBlock
