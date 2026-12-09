import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflectionPointBasic
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import LocalDensityMass.Geometry.WallForm.LinearAlgebraWallBlock

/-! Source lem3d: the localized interpolation, with both inverse
matrices and the entire Gram equation. The parameter may be zero. -/
noncomputable section
namespace LocalDensityMass.WallBinaryFamily
open Matrix
open scoped TensorProduct
universe u
variable {A : Type u} [CommRing A] {n j : ℕ}

/-- The source skew matrix. No inverse of two is used. -/
def skew (c : A) : Matrix (Fin 2) (Fin 2) A := !![0,c;-c,0]

theorem skew_transpose (c : A) : (skew c).transpose = -skew c := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [skew]

theorem skew_det (c : A) : (skew c).det = c^2 := by
  simp [skew, Matrix.det_fin_two, pow_two]

/-- Reindex-free skew matrix, retaining the selected block's index type. -/
def upperSkew (E : Matrix (Fin j) (Fin j) A) : Matrix (Fin j) (Fin j) A :=
  fun r s => if r=s then 0 else if r.val<s.val then E r s else -E s r

theorem upperSkew_transpose (E : Matrix (Fin j) (Fin j) A) :
    (upperSkew E).transpose = -upperSkew E := by
  ext r s
  by_cases h : r=s
  · subst s; simp [upperSkew]
  · have hv : r.val ≠ s.val := fun he => h (Fin.ext he)
    by_cases hl : r.val<s.val
    · have hn : ¬ s.val<r.val := by omega
      simp [upperSkew,h,Ne.symm h,hl,hn]
    · have hr : s.val<r.val := by omega
      simp [upperSkew,h,Ne.symm h,hl,hr]

theorem upperSkew_two (E : Matrix (Fin 2) (Fin 2) A) : upperSkew E=skew (E 0 1) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [upperSkew,skew]

theorem upperSkew_unit (E : Matrix (Fin j) (Fin j) A) (hj : j=2)
    (hE : ∀ r s, r ≠ s → IsUnit (E r s)) : IsUnit (upperSkew E).det := by
  subst j
  rw [upperSkew_two,skew_det]
  exact (hE 0 1 (by decide)).pow 2

theorem upperSkew_scalar_zero {T : Type u} [CommRing T] (φ : A →+* T) (π : A)
    (hπ : φ π=0) (E : Matrix (Fin j) (Fin j) A)
    (hd : ∀ r, π ∣ E r r) (hs : ∀ r s, r ≠ s → π ∣ (E r s+E s r)) :
    (E-upperSkew E).map φ=0 := by
  have hz : ∀ a : A, π ∣ a → φ a=0 := by
    rintro a ⟨b,rfl⟩
    simp [hπ]
  ext r s
  by_cases h : r=s
  · subst s; simp [upperSkew,hz _ (hd r)]
  · by_cases hl : r.val<s.val
    · simp [upperSkew,h,hl]
    · have he := hz _ (hs r s h)
      simpa [upperSkew,h,hl,sub_neg_eq_add] using he

/-- E(t)=J+t(E-J), over the one-variable polynomial algebra. -/
def interpolation (J E : Matrix (Fin j) (Fin j) A) :
    Matrix (Fin j) (Fin j) (MvPolynomial (Fin 1) A) :=
  J.map MvPolynomial.C + (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) A) • (E-J).map MvPolynomial.C

def determinant (J E : Matrix (Fin j) (Fin j) A) : MvPolynomial (Fin 1) A :=
  (interpolation J E).det

abbrev Ring (J E : Matrix (Fin j) (Fin j) A) := Localization.Away (determinant J E)

def parameter (J E : Matrix (Fin j) (Fin j) A) : Ring J E :=
  algebraMap (MvPolynomial (Fin 1) A) (Ring J E) (MvPolynomial.X 0)

def matrix (J E : Matrix (Fin j) (Fin j) A) : Matrix (Fin j) (Fin j) (Ring J E) :=
  (interpolation J E).map (algebraMap _ _)

theorem matrix_unit (J E : Matrix (Fin j) (Fin j) A) : IsUnit (matrix J E).det := by
  have hd := (algebraMap (MvPolynomial (Fin 1) A) (Ring J E)).map_det (interpolation J E)
  simp only [RingHom.mapMatrix_apply] at hd
  change IsUnit ((interpolation J E).map (algebraMap _ _)).det
  rw [← hd]
  exact IsLocalization.Away.algebraMap_isUnit (determinant J E)

theorem matrix_eq (J E : Matrix (Fin j) (Fin j) A) :
    matrix J E = J.map (algebraMap A (Ring J E)) +
      parameter J E • (E-J).map (algebraMap A (Ring J E)) := by
  ext r s
  simp only [matrix, interpolation, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply]
  simp only [smul_eq_mul, map_add, map_mul, map_sub]
  simp [parameter,
    IsScalarTower.algebraMap_apply A (MvPolynomial (Fin 1) A) (Ring J E)]

/-- Literal eq3j, valid on the whole localization, including t=0. -/
theorem symmetric_sum (J E : Matrix (Fin j) (Fin j) A) (hJ : J.transpose = -J) :
    matrix J E + (matrix J E).transpose =
      parameter J E • (E+E.transpose).map (algebraMap A (Ring J E)) := by
  rw [matrix_eq]
  ext r s
  have hj : J s r = -J r s := congrArg (fun M => M r s) hJ
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.sub_apply, smul_eq_mul, map_add, map_sub, hj, map_neg]
  ring

/-- Scaled source rows, without cancellation of the parameter. -/
theorem rows (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hZY : Z.transpose*H=a • Y) :
    (parameter J E • Z.map (algebraMap A (Ring J E))).transpose *
      H.map (algebraMap A (Ring J E)) =
      (parameter J E * algebraMap A (Ring J E) a) • Y.map (algebraMap A (Ring J E)) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul (R := Ring J E) (α := Ring J E) (parameter J E) _ _]
  rw [← Matrix.transpose_map, ← Matrix.map_mul, hZY]
  ext r s
  simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The h point on Spec A[t,det(E(t))⁻¹]. -/
def point (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hH : H.IsSymm)
    (hJ : J.transpose = -J) (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y) :
    NaiveOrthogonal.Point H (Ring J E) where
  matrix := WallBlock.factor (parameter J E • Z.map (algebraMap A (Ring J E)))
    (matrix J E) (Y.map (algebraMap A (Ring J E)))
  inverse := WallBlock.inverse (parameter J E • Z.map (algebraMap A (Ring J E)))
    (matrix J E) (Y.map (algebraMap A (Ring J E)))
  mul_inverse := WallBlock.factor_mul_inverse _ _ _ (matrix_unit J E) (by
    rw [Matrix.mul_smul (R := Ring J E) (α := Ring J E) _ (parameter J E) _, ← Matrix.map_mul, hYZ, ← symmetric_sum J E hJ])
  inverse_mul := WallBlock.inverse_mul_factor _ _ _ (matrix_unit J E) (by
    rw [Matrix.mul_smul (R := Ring J E) (α := Ring J E) _ (parameter J E) _, ← Matrix.map_mul, hYZ, ← symmetric_sum J E hJ])
  gram_eq := WallBlock.factor_gram _ (parameter J E * algebraMap A (Ring J E) a)
    _ _ _ (by exact hH.map _) (matrix_unit J E)
    (by rw [Matrix.mul_smul (R := Ring J E) (α := Ring J E) _ (parameter J E) _, ← Matrix.map_mul, hYZ, ← symmetric_sum J E hJ])
    (rows H a Z Y J E hZY)

theorem point_matrix (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hH : H.IsSymm)
    (hJ : J.transpose = -J) (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y) :
    (point H a Z Y J E hH hJ hYZ hZY).matrix =
      1-parameter J E • (Z.map (algebraMap A (Ring J E))*(matrix J E)⁻¹*
        Y.map (algebraMap A (Ring J E))) := by
  dsimp only [point,WallBlock.factor]
  rw [Matrix.smul_mul (R := Ring J E) (α := Ring J E),
    Matrix.smul_mul (R := Ring J E) (α := Ring J E)]

theorem point_inverse (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hH : H.IsSymm)
    (hJ : J.transpose = -J) (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y) :
    (point H a Z Y J E hH hJ hYZ hZY).inverse =
      1-parameter J E • (Z.map (algebraMap A (Ring J E))*((matrix J E)⁻¹).transpose*
        Y.map (algebraMap A (Ring J E))) := by
  dsimp only [point,WallBlock.inverse]
  rw [Matrix.smul_mul (R := Ring J E) (α := Ring J E),
    Matrix.smul_mul (R := Ring J E) (α := Ring J E)]

theorem smooth (J E : Matrix (Fin j) (Fin j) A) : Algebra.Smooth A (Ring J E) :=
  PrincipalOpen.smooth (determinant J E)

/-- Evaluation of the entire interpolated matrix. -/
theorem interpolation_evaluate (J E : Matrix (Fin j) (Fin j) A) (t : A) :
    (interpolation J E).map (MvPolynomial.aeval (fun _ => t)).toRingHom = J+t • (E-J) := by
  ext r s
  simp [interpolation, Matrix.smul_apply, smul_eq_mul]

theorem determinant_zero (J E : Matrix (Fin j) (Fin j) A) :
    MvPolynomial.aeval (fun _ => (0 : A)) (determinant J E)=J.det := by
  have hd := (MvPolynomial.aeval (fun _ => (0 : A))).toRingHom.map_det (interpolation J E)
  change (MvPolynomial.aeval (fun _ => (0 : A))) (interpolation J E).det = _
  change (MvPolynomial.aeval (fun _ => (0 : A))).toRingHom (interpolation J E).det = _
  rw [hd]
  change ((interpolation J E).map (MvPolynomial.aeval (fun _ => (0 : A))).toRingHom).det = _
  rw [interpolation_evaluate]
  simp

theorem determinant_one (J E : Matrix (Fin j) (Fin j) A) :
    MvPolynomial.aeval (fun _ => (1 : A)) (determinant J E)=E.det := by
  have hd := (MvPolynomial.aeval (fun _ => (1 : A))).toRingHom.map_det (interpolation J E)
  change (MvPolynomial.aeval (fun _ => (1 : A))) (interpolation J E).det = _
  change (MvPolynomial.aeval (fun _ => (1 : A))).toRingHom (interpolation J E).det = _
  rw [hd]
  change ((interpolation J E).map (MvPolynomial.aeval (fun _ => (1 : A))).toRingHom).det = _
  rw [interpolation_evaluate]
  simp

def zeroEvaluation (J E : Matrix (Fin j) (Fin j) A) (hJ : IsUnit J.det) : Ring J E →ₐ[A] A :=
  PrincipalOpen.lift (determinant J E) ⟨fun _ => 0, by rwa [determinant_zero]⟩

def oneEvaluation (J E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) : Ring J E →ₐ[A] A :=
  PrincipalOpen.lift (determinant J E) ⟨fun _ => 1, by rwa [determinant_one]⟩

@[simp] theorem zeroEvaluation_parameter (J E : Matrix (Fin j) (Fin j) A) (hJ : IsUnit J.det) :
    zeroEvaluation J E hJ (parameter J E)=0 := by
  exact (PrincipalOpen.lift_algebraMap (T := A) (determinant J E)
    ⟨fun (_ : Fin 1) => (0 : A), by rwa [determinant_zero]⟩ (MvPolynomial.X 0)).trans
      (MvPolynomial.aeval_X (fun (_ : Fin 1) => (0 : A)) 0)

@[simp] theorem oneEvaluation_parameter (J E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    oneEvaluation J E hE (parameter J E)=1 := by
  exact (PrincipalOpen.lift_algebraMap (T := A) (determinant J E)
    ⟨fun (_ : Fin 1) => (1 : A), by rwa [determinant_one]⟩ (MvPolynomial.X 0)).trans
      (MvPolynomial.aeval_X (fun (_ : Fin 1) => (1 : A)) 0)

@[simp] theorem zeroEvaluation_matrix (J E : Matrix (Fin j) (Fin j) A) (hJ : IsUnit J.det) :
    (matrix J E).map (zeroEvaluation J E hJ).toRingHom=J := by
  ext r s
  simp only [matrix_eq, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply]
  simp only [smul_eq_mul]
  simp

@[simp] theorem oneEvaluation_matrix (J E : Matrix (Fin j) (Fin j) A) (hE : IsUnit E.det) :
    (matrix J E).map (oneEvaluation J E hE).toRingHom=E := by
  ext r s
  simp only [matrix_eq, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply]
  simp only [smul_eq_mul]
  simp

theorem point_zero (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hH : H.IsSymm)
    (hJ : J.transpose = -J) (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y)
    (huJ : IsUnit J.det) :
    NaiveOrthogonal.Point.mapHom H (zeroEvaluation J E huJ)
      (point H a Z Y J E hH hJ hYZ hZY) = 1 := by
  apply NaiveOrthogonal.Point.matrix_injective H
  change (WallBlock.factor _ _ _).map (zeroEvaluation J E huJ).toRingHom = 1
  rw [WallBlock.factor_map _ _ _ _ (matrix_unit J E)]
  have hz : (parameter J E • Z.map (algebraMap A (Ring J E))).map
      (zeroEvaluation J E huJ).toRingHom = 0 := by
    ext r s
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hz]
  simp [WallBlock.factor]

theorem point_one (H : Matrix (Fin n) (Fin n) A) (a : A)
    (Z : Matrix (Fin n) (Fin j) A) (Y : Matrix (Fin j) (Fin n) A)
    (J E : Matrix (Fin j) (Fin j) A) (hH : H.IsSymm)
    (hJ : J.transpose = -J) (hYZ : Y*Z=E+E.transpose) (hZY : Z.transpose*H=a • Y)
    (hE : IsUnit E.det) :
    NaiveOrthogonal.Point.mapHom H (oneEvaluation J E hE)
      (point H a Z Y J E hH hJ hYZ hZY) = WallBlock.point H a Z E Y hH hE hYZ hZY := by
  apply NaiveOrthogonal.Point.matrix_injective H
  change (WallBlock.factor _ _ _).map (oneEvaluation J E hE).toRingHom = WallBlock.factor Z E Y
  rw [WallBlock.factor_map _ _ _ _ (matrix_unit J E), oneEvaluation_matrix]
  have hz : (parameter J E • Z.map (algebraMap A (Ring J E))).map
      (oneEvaluation J E hE).toRingHom = Z := by
    ext r s
    simp [Matrix.smul_apply, smul_eq_mul]
  have hy : (Y.map (algebraMap A (Ring J E))).map (oneEvaluation J E hE).toRingHom = Y := by
    ext r s
    simp
  rw [hz,hy]

variable {T : Type u} [CommRing T] [Algebra A T]

/-- The whole determinant reduces to a constant when E-J reduces to zero. -/
theorem determinant_scalar (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) :
    MvPolynomial.map (algebraMap A T) (determinant J E) =
      MvPolynomial.C ((J.map (algebraMap A T)).det) := by
  have hi : (interpolation J E).map (MvPolynomial.map (algebraMap A T)) =
      (J.map (algebraMap A T)).map MvPolynomial.C := by
    ext r s
    have hz := congrArg (fun M => M r s) hEJ
    simp only [Matrix.map_apply, Matrix.zero_apply] at hz
    have he : algebraMap A T (E r s) = algebraMap A T (J r s) := by
      apply sub_eq_zero.mp
      simpa only [Matrix.sub_apply, map_sub] using hz
    simp [interpolation, Matrix.smul_apply, smul_eq_mul, he]
  have hd := (MvPolynomial.map (algebraMap A T)).map_det (interpolation J E)
  have hc := (MvPolynomial.C : T →+* MvPolynomial (Fin 1) T).map_det (J.map (algebraMap A T))
  simp only [RingHom.mapMatrix_apply] at hd hc
  change MvPolynomial.map (algebraMap A T) (interpolation J E).det = _
  rw [hd,hi,← hc]

/-- Scalar fibre algebra is the entire affine-line coordinate algebra. -/
def scalarEquiv (J E : Matrix (Fin j) (Fin j) A)
    (hEJ : (E-J).map (algebraMap A T)=0) (hJ : IsUnit J.det) :
    T ⊗[A] Ring J E ≃ₐ[T] MvPolynomial (Fin 1) T := by
  let p := MvPolynomial.map (algebraMap A T) (determinant J E)
  have hp : IsUnit p := by
    dsimp [p]
    rw [determinant_scalar J E hEJ]
    have hd := (algebraMap A T).map_det J
    simp only [RingHom.mapMatrix_apply] at hd
    rw [← hd]
    exact (hJ.map (algebraMap A T)).map MvPolynomial.C
  exact (PrincipalOpen.baseChangeEquiv (T := T) (determinant J E)).trans
    ((IsLocalization.atUnit (MvPolynomial (Fin 1) T) (Localization.Away p) p hp).symm.restrictScalars T)

end LocalDensityMass.WallBinaryFamily
