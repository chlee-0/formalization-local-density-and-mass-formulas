import LocalDensityMass.Foundations.GroupSchemes.InitialEnd

/-! Cho2016 Proposition3.3 on same initial integral algebra.
Only F uses the inverse Gram. No stabilized T/H or model comparison is asserted. -/
noncomputable section
open scoped Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

private theorem initialAdjoint_map_mul (M N : Matrix (Fin n) (Fin n) A) :
    (M*N).map (algebraMap A F)=M.map (algebraMap A F)*N.map (algebraMap A F) := by
  simpa only [RingHom.mapMatrix_apply] using (algebraMap A F).mapMatrix.map_mul M N

private theorem initialAdjoint_gramLeft_injective :
    Function.Injective (fun X : Matrix (Fin n) (Fin n) A => L.gram*X) := by
  intro X Y h
  let φ := algebraMap A F
  let G := L.gram.map φ
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr L.generic_det_ne_zero
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map φ) h
  rw [initialAdjoint_map_mul,initialAdjoint_map_mul] at hm
  have he : X.map φ=Y.map φ :=
    Matrix.mul_right_injective_of_inv G⁻¹ G (Matrix.nonsing_inv_mul G hu) hm
  ext i j
  exact IsFractionRing.injective A F (congrFun (congrFun he i) j)

private def initialAdjoint_raw (X : L.initialEnd) : L.initialEnd := by
  let Y := Classical.choose X.property
  have hY : L.gram*X.val=Y*L.gram := Classical.choose_spec X.property
  refine ⟨Y.transpose,⟨X.val.transpose,?_⟩⟩
  have ht := congrArg Matrix.transpose hY
  simpa only [Matrix.transpose_mul,L.gram_symmetric.eq] using ht.symm

private theorem initialAdjoint_raw_gram (X : L.initialEnd) :
    L.gram*(initialAdjoint_raw L X).val=X.val.transpose*L.gram := by
  change L.gram*(Classical.choose X.property).transpose=X.val.transpose*L.gram
  have ht := congrArg Matrix.transpose (Classical.choose_spec X.property)
  simpa only [Matrix.transpose_mul,L.gram_symmetric.eq] using ht.symm

/-- The h-adjoint is integral and preserves same dual. -/
def initialAdjoint : L.initialEnd →ₗ[A] L.initialEnd where
  toFun := initialAdjoint_raw L
  map_add' X Y := by
    apply Subtype.ext
    apply initialAdjoint_gramLeft_injective L
    change L.gram*(initialAdjoint_raw L (X+Y)).val=
      L.gram*((initialAdjoint_raw L X).val+(initialAdjoint_raw L Y).val)
    rw [initialAdjoint_raw_gram,Matrix.mul_add,initialAdjoint_raw_gram,initialAdjoint_raw_gram]
    change (X.val+Y.val).transpose*L.gram=X.val.transpose*L.gram+Y.val.transpose*L.gram
    rw [Matrix.transpose_add,Matrix.add_mul]
  map_smul' a X := by
    apply Subtype.ext
    apply initialAdjoint_gramLeft_injective L
    change L.gram*(initialAdjoint_raw L (a • X)).val=L.gram*(a • (initialAdjoint_raw L X).val)
    rw [initialAdjoint_raw_gram,Matrix.mul_smul,initialAdjoint_raw_gram]
    change (a • X.val).transpose*L.gram=a • (X.val.transpose*L.gram)
    rw [Matrix.transpose_smul,Matrix.smul_mul]

/-- The whole integral adjoint equation uses h Gram, not polar2h. -/
theorem initialAdjoint_gram (X : L.initialEnd) :
    L.gram*(L.initialAdjoint X).val=X.val.transpose*L.gram :=
  initialAdjoint_raw_gram L X

/-- Cho3.3: the same integral adjoint applied twice is the endomorphism. -/
theorem initialAdjoint_involutive : Function.Involutive L.initialAdjoint := by
  intro X
  apply Subtype.ext
  apply initialAdjoint_gramLeft_injective L
  have ht := congrArg Matrix.transpose (L.initialAdjoint_gram X)
  have he : (L.initialAdjoint X).val.transpose*L.gram=L.gram*X.val := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,L.gram_symmetric.eq] using ht
  calc
    L.gram*(L.initialAdjoint (L.initialAdjoint X)).val=
      (L.initialAdjoint X).val.transpose*L.gram := L.initialAdjoint_gram _
    _=L.gram*X.val := he

/-- Product reversal inside same integral T0. -/
theorem initialAdjoint_mul (X Y : L.initialEnd) :
    L.initialAdjoint (X*Y)=L.initialAdjoint Y*L.initialAdjoint X := by
  apply Subtype.ext
  apply initialAdjoint_gramLeft_injective L
  change L.gram*(L.initialAdjoint (X*Y)).val=
    L.gram*((L.initialAdjoint Y).val*(L.initialAdjoint X).val)
  calc
    L.gram*(L.initialAdjoint (X*Y)).val=(X.val*Y.val).transpose*L.gram :=
      L.initialAdjoint_gram _
    _=Y.val.transpose*(X.val.transpose*L.gram) := by rw [Matrix.transpose_mul,Matrix.mul_assoc]
    _=Y.val.transpose*(L.gram*(L.initialAdjoint X).val) :=
      congrArg (fun M => Y.val.transpose*M) (L.initialAdjoint_gram X).symm
    _=(Y.val.transpose*L.gram)*(L.initialAdjoint X).val := (mul_assoc _ _ _).symm
    _=(L.gram*(L.initialAdjoint Y).val)*(L.initialAdjoint X).val :=
      congrArg (fun M => M*(L.initialAdjoint X).val) (L.initialAdjoint_gram Y).symm
    _=L.gram*((L.initialAdjoint Y).val*(L.initialAdjoint X).val) := mul_assoc _ _ _

/-- Cho's h(Xv,w)=h(v,Xad w) on every vector of the same generic space. -/
theorem initialAdjoint_pairing (X : L.initialEnd) (v w : Fin n → F) :
    L.genericPairing (X.val.map (algebraMap A F) *ᵥ v) w=
      L.genericPairing v ((L.initialAdjoint X).val.map (algebraMap A F) *ᵥ w) := by
  let φ := algebraMap A F
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) A => M.map φ)
    (L.initialAdjoint_gram X)
  rw [initialAdjoint_map_mul,initialAdjoint_map_mul] at hm
  have ht : X.val.transpose.map φ=(X.val.map φ).transpose := rfl
  rw [ht] at hm
  simp only [genericPairing,Matrix.toBilin'_apply']
  rw [Matrix.mulVec_mulVec,hm,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
end LocalDensityMass.BasedLattice
