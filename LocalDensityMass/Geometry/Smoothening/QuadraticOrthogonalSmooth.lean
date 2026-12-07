import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCorrection

/-! Square-zero lifts of the same full quadratic coordinate ring when
its polar determinant is a unit. No inverse of two or reduced-test restriction. -/
noncomputable section
open Matrix Module
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section Correction
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q C : QuadraticForm B V)

/-- Congruent ALL-vector quadratic forms have congruent polar matrices. -/
theorem polar_matrix_quotient_eq (I : Ideal B) (hE : ∀ x, (C-Q) x ∈ I) :
    (LinearMap.BilinForm.toMatrix b C.polarBilin).map (Ideal.Quotient.mk I) =
      (LinearMap.BilinForm.toMatrix b Q.polarBilin).map (Ideal.Quotient.mk I) := by
  have h (x : V) : Ideal.Quotient.mk I (C x) = Ideal.Quotient.mk I (Q x) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hE x)
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_sub, h]

/-- The pulled-back form's polar determinant is a unit by the nilpotent quotient. -/
theorem polar_det_isUnit_of_squareZero_congruent (I : Ideal B) (hI : I^2=⊥)
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)
    (hE : ∀ x, (C-Q) x ∈ I) :
    IsUnit (LinearMap.BilinForm.toMatrix b C.polarBilin).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply NaiveOrthogonal.matrix_isUnit_of_quotient I ⟨2,hI⟩
  rw [polar_matrix_quotient_eq b Q C I hE]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd : Ideal.Quotient.mk I (LinearMap.BilinForm.toMatrix b Q.polarBilin).det =
      ((LinearMap.BilinForm.toMatrix b Q.polarBilin).map (Ideal.Quotient.mk I)).det :=
    RingHom.map_det (Ideal.Quotient.mk I) _
  exact hd ▸ hQ.map (Ideal.Quotient.mk I)

/-- Correct the pulled-back quadratic form to the target, with every diagonal retained. -/
theorem squareZero_congruent_correction (I : Ideal B) (hI : I^2=⊥)
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)
    (hE : ∀ x, (C-Q) x ∈ I) (x : V) :
    C (Matrix.toLin b b (1-quadraticDefectCorrection b C (C-Q)) x) = Q x := by
  rw [squareZero_quadraticDefectCorrection b C I hI
    (polar_det_isUnit_of_squareZero_congruent b Q C I hI hQ hE) (C-Q) hE]
  change C x - (C x-Q x) = Q x
  abel
end Correction

variable {A M B U : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [CommRing B] [Algebra A B] [CommRing U] [Algebra A U]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- The coefficient map commutes with matrix action on all tensor vectors. -/
theorem action_natural (φ : B →ₐ[A] U) (P : Matrix (Fin r) (Fin r) B) (x : B ⊗[A] M) :
    ScalarExtension.map φ (Matrix.toLin (b.baseChange B) (b.baseChange B) P x) =
      Matrix.toLin (b.baseChange U) (b.baseChange U) (P.map φ) (ScalarExtension.map φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t x =>
    have hx : t ⊗ₜ[A] x = t • ((1 : B) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx, map_smul, ScalarExtension.map_smul, action_natural_tmul,
      ScalarExtension.map_smul, map_smul, ScalarExtension.map_tmul, map_one]

/-- Every full quadratic point over a square-zero quotient lifts.
Both inverse matrices and the entire quadratic form are retained. -/
theorem exists_quadratic_point_lift_squareZero
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)
    (I : Ideal B) (hI : I^2=⊥) (g : pointGroup b Q (B ⧸ I)) :
    ∃ y : pointGroup b Q B, pointMap b Q (Ideal.Quotient.mkₐ A I) y = g := by
  classical
  let q := Ideal.Quotient.mkₐ A I
  let P : Matrix (Fin r) (Fin r) B := fun i j =>
    (Ideal.Quotient.mk_surjective (g.val.matrix i j)).choose
  have hP : P.map q = g.val.matrix := by
    apply Matrix.ext
    intro i j
    exact (Ideal.Quotient.mk_surjective (g.val.matrix i j)).choose_spec
  let bt := b.baseChange B
  let Qt := ScalarExtension.quadratic (T := B) Q
  let C := Qt.comp (Matrix.toLin bt bt P)
  let E := C-Qt
  have hE : ∀ x, E x ∈ I := by
    intro x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Qt (Matrix.toLin bt bt P x) - Qt x) = 0
    rw [map_sub, ← ScalarExtension.quadratic_natural q Q,
      ← ScalarExtension.quadratic_natural q Q, action_natural b q P, hP]
    exact sub_eq_zero.mpr (g.property (ScalarExtension.map q x))
  let N := quadraticDefectCorrection bt C E
  let R := 1-N
  let Z := P*R
  have hR : R.map q = 1 := quadraticDefectCorrection_reduction bt C I E hE
  have hZ : Z.map q = g.val.matrix := by
    rw [Matrix.map_mul, hR, Matrix.mul_one, hP]
  have hu : IsUnit Z := NaiveOrthogonal.matrix_isUnit_of_quotient I ⟨2,hI⟩ Z (by
    change IsUnit (Z.map q)
    rw [hZ]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse g.val.mul_inverse))
  let y0 : NaiveOrthogonal.Point (0 : Matrix (Fin r) (Fin r) A) B :=
    { matrix := Z
      inverse := Z⁻¹
      mul_inverse := Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      inverse_mul := Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      gram_eq := by simp }
  have hQt := scalar_polar_det_isUnit (T := B) b Q hQ
  have hy : ∀ x, Qt (Matrix.toLin bt bt Z x) = Qt x := by
    intro x
    have h := squareZero_congruent_correction bt Qt C I hI hQt hE x
    rw [QuadraticMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin_mul] at h
    exact h
  let y : pointGroup b Q B := ⟨y0,hy⟩
  refine ⟨y, ?_⟩
  apply Subtype.ext
  apply NaiveOrthogonal.Point.ext
  · exact hZ
  · have hyi := (pointMap b Q q y).val.mul_inverse
    change Z.map q * (pointMap b Q q y).val.inverse = 1 at hyi
    rw [hZ] at hyi
    rw [← Matrix.one_mul ((pointMap b Q q y).val.inverse), ← g.val.inverse_mul,
      Matrix.mul_assoc, hyi, Matrix.mul_one]

/-- Formal smoothness of the same represented full quadratic coordinate ring,
derived from its all-algebra square-zero point lifting. -/
theorem formallySmooth_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    Algebra.FormallySmooth A (Ring b Q) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  obtain ⟨y,hy⟩ := exists_quadratic_point_lift_squareZero b Q hQ I hI (represented b Q f)
  refine ⟨(represented b Q).symm y, ?_⟩
  apply (represented b Q).injective
  rw [represented_natural, Equiv.apply_symm_apply, hy]

/-- Finite type over a Noetherian base supplies finite presentation internally. -/
theorem smooth_of_polar_det_isUnit [IsNoetherianRing A]
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    Algebra.Smooth A (Ring b Q) := by
  letI : Algebra.FiniteType A (Ring b Q) := finiteType b Q
  exact ⟨formallySmooth_of_polar_det_isUnit b Q hQ,
    Algebra.FinitePresentation.of_finiteType.mp (finiteType b Q)⟩
end LocalDensityMass.QuadraticOrthogonal
