import LocalDensityMass.Foundations.Representations.FixedVectorMatrixLift
import LocalDensityMass.Geometry.Smoothening.QuadraticTangentRank

/-! The normalized radical projector and its scalar splitting.
An auxiliary bilinear pairing supplies a solver, never a replacement quadratic form. -/
noncomputable section
open Matrix Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section Projector
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  (r₀ : V) (ℓ : V →ₗ[B] B)

/-- The projection along the normalized radical line. -/
def radicalProjection : V →ₗ[B] V := LinearMap.id - ℓ.smulRight r₀

theorem radicalProjection_apply (x : V) :
    radicalProjection r₀ ℓ x = x - ℓ x • r₀ := rfl

theorem radicalProjection_radical (hℓ : ℓ r₀ = 1) : radicalProjection r₀ ℓ r₀ = 0 := by
  simp only [radicalProjection_apply,hℓ,one_smul,sub_self]

theorem radicalProjection_mem (hℓ : ℓ r₀ = 1) (x : V) :
    radicalProjection r₀ ℓ x ∈ LinearMap.ker ℓ := by
  change ℓ (x-ℓ x • r₀) = 0
  simp only [map_sub,map_smul,hℓ,smul_eq_mul,mul_one,sub_self]

theorem radicalProjection_decomposition (x : V) :
    radicalProjection r₀ ℓ x + ℓ x • r₀ = x := sub_add_cancel _ _

/-- Both inverse linear maps of the exact complement/line splitting on ANY ring. -/
def radicalSplit (hℓ : ℓ r₀ = 1) : V ≃ₗ[B] (LinearMap.ker ℓ × B) where
  toFun x := (⟨radicalProjection r₀ ℓ x,radicalProjection_mem r₀ ℓ hℓ x⟩,ℓ x)
  invFun y := y.1.val + y.2 • r₀
  left_inv := radicalProjection_decomposition r₀ ℓ
  right_inv y := by
    have hy : ℓ y.1.val = 0 := y.1.property
    apply Prod.ext
    · apply Subtype.ext
      change y.1.val + y.2 • r₀ - ℓ (y.1.val + y.2 • r₀) • r₀ = y.1.val
      simp only [map_add,map_smul,hy,hℓ,smul_eq_mul,mul_one,zero_add,add_sub_cancel_right]
    · change ℓ (y.1.val+y.2 • r₀) = y.2
      simp only [map_add,map_smul,hy,hℓ,smul_eq_mul,mul_one,zero_add]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext; exact map_add (radicalProjection r₀ ℓ) x y
    · exact map_add ℓ x y
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext; exact map_smul (radicalProjection r₀ ℓ) a x
    · exact map_smul ℓ a x

/-- Auxiliary polar pairing with the normalized line restored. -/
def augmentedPolar (Q : QuadraticForm B V) : LinearMap.BilinForm B V :=
  Q.polarBilin + ℓ.smulRight ℓ

theorem augmentedPolar_apply (Q : QuadraticForm B V) (x y : V) :
    augmentedPolar ℓ Q x y = Q.polarBilin x y + ℓ x * ℓ y := rfl
end Projector

section Scalar
variable {k V B C : Type u} [CommRing k] [AddCommGroup V] [Module k V]
  [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- Exact scalar extension of the functional, with tensor actions. -/
def scalarFunctional (ℓ : V →ₗ[k] k) : B ⊗[k] V →ₗ[B] B :=
  (AlgebraTensorModule.rid k B B).toLinearMap.comp (ℓ.baseChange B)

@[simp] theorem scalarFunctional_tmul (ℓ : V →ₗ[k] k) (a : B) (x : V) :
    scalarFunctional (B := B) ℓ (a ⊗ₜ[k] x) = a * algebraMap k B (ℓ x) := by
  simp [scalarFunctional,AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

theorem scalarFunctional_normalized (r₀ : V) (ℓ : V →ₗ[k] k) (hℓ : ℓ r₀ = 1) :
    scalarFunctional (B := B) ℓ (1 ⊗ₜ[k] r₀) = 1 := by
  simp only [scalarFunctional_tmul,hℓ,map_one,mul_one]

theorem scalarFunctional_natural (ℓ : V →ₗ[k] k) (φ : B →ₐ[k] C) (x : B ⊗[k] V) :
    scalarFunctional (B := C) ℓ (ScalarExtension.map φ x) =
      φ (scalarFunctional (B := B) ℓ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x => simp only [ScalarExtension.map_tmul,scalarFunctional_tmul,map_mul,AlgHom.commutes]

/-- The receiving projector is the base change of the projector. -/
theorem radicalProjection_baseChange (r₀ : V) (ℓ : V →ₗ[k] k) :
    radicalProjection ((1 : B) ⊗ₜ[k] r₀) (scalarFunctional (B := B) ℓ) =
      (radicalProjection r₀ ℓ).baseChange B := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    simp only [radicalProjection_apply,scalarFunctional_tmul,LinearMap.baseChange_tmul,
      TensorProduct.tmul_sub,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      smul_eq_mul,mul_one]
    congr 1
    simp only [Algebra.smul_def,mul_comm]

/-- Scalar-extension splitting retains both inverse maps even over zero algebras. -/
def scalarRadicalSplit (r₀ : V) (ℓ : V →ₗ[k] k) (hℓ : ℓ r₀ = 1) :
    (B ⊗[k] V) ≃ₗ[B] (LinearMap.ker (scalarFunctional (B := B) ℓ) × B) :=
  radicalSplit ((1 : B) ⊗ₜ[k] r₀) (scalarFunctional (B := B) ℓ) (scalarFunctional_normalized r₀ ℓ hℓ)
end Scalar

section Field
variable {k V B : Type u} [Field k] [AddCommGroup V] [Module k V] [Module.Free k V]
  [CommRing B] [Algebra k B] {r : ℕ} (b : Basis (Fin r) k V)
  (Q : QuadraticForm k V) (r₀ : V) (ℓ : V →ₗ[k] k)

/-- Radical and normalized functional imply auxiliary nondegeneracy. -/
theorem augmentedPolar_nondegenerate (hℓ : ℓ r₀ = 1)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    (augmentedPolar ℓ Q).Nondegenerate := by
  have hr : r₀ ∈ LinearMap.ker Q.polarBilin := by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton r₀)
  have hright (x : V) : Q.polarBilin x r₀ = 0 :=
    (QuadraticMap.polar_comm Q x r₀).trans (LinearMap.congr_fun hr x)
  have href : (augmentedPolar ℓ Q).IsRefl := by
    intro x y h
    change QuadraticMap.polar (Q : V → k) y x + ℓ y * ℓ x = 0
    rw [QuadraticMap.polar_comm Q y x,mul_comm (ℓ y) (ℓ x)]
    exact h
  apply href.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have hxℓ : ℓ x = 0 := by
    have h := hx r₀
    simpa only [augmentedPolar_apply,hright,hℓ,mul_one,zero_add] using h
  have hxker : x ∈ LinearMap.ker Q.polarBilin := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have h := hx y
    simpa only [augmentedPolar_apply,hxℓ,zero_mul,add_zero,LinearMap.zero_apply] using h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hker ▸ hxker)
  have ha0 : a = 0 := by
    have h := congrArg ℓ ha
    simpa only [map_smul,hℓ,smul_eq_mul,mul_one,hxℓ] using h
  rw [← ha,ha0,zero_smul]

/-- Entire auxiliary matrix maps to its receiving matrix. -/
theorem augmentedPolar_matrix_scalar :
    LinearMap.BilinForm.toMatrix (b.baseChange B)
      (augmentedPolar (scalarFunctional ℓ) (ScalarExtension.quadratic (T := B) Q)) =
        (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).map (algebraMap k B) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,LinearMap.BilinForm.toMatrix_apply,Basis.baseChange_apply,
    augmentedPolar_apply,scalarFunctional_tmul,one_mul,ScalarExtension.quadratic_polar,
    LinearMap.BilinForm.baseChange_tmul,mul_one,Algebra.smul_def,map_add,map_mul]

/-- Determinant unit extends to every receiving algebra. -/
theorem augmentedPolar_det_isUnit_scalar (hℓ : ℓ r₀ = 1)
    (hker : LinearMap.ker Q.polarBilin = Submodule.span k {r₀}) :
    IsUnit (LinearMap.BilinForm.toMatrix (b.baseChange B)
      (augmentedPolar (scalarFunctional ℓ) (ScalarExtension.quadratic (T := B) Q))).det := by
  have hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det :=
    isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (augmentedPolar_nondegenerate Q r₀ ℓ hℓ hker))
  have hd : algebraMap k B (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det =
      ((LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).map (algebraMap k B)).det :=
    RingHom.map_det (algebraMap k B) _
  rw [augmentedPolar_matrix_scalar b Q ℓ]
  exact hd ▸ hu.map (algebraMap k B)
end Field

section DefectSolver
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q : QuadraticForm B V)
  (r₀ : V) (ℓ : V →ₗ[B] B)

/-- The triangular quadratic representative restricted by the projector. -/
def projectedRepresentative (E : QuadraticForm B V) : LinearMap.BilinForm B V :=
  LinearMap.BilinForm.comp (E.toBilin b) (radicalProjection r₀ ℓ) (radicalProjection r₀ ℓ)

theorem projectedRepresentative_apply (E : QuadraticForm B V) (x y : V) :
    projectedRepresentative b r₀ ℓ E x y =
      E.toBilin b (radicalProjection r₀ ℓ x) (radicalProjection r₀ ℓ y) := rfl

theorem projectedRepresentative_radical (hℓ : ℓ r₀ = 1) (E : QuadraticForm B V) (x : V) :
    projectedRepresentative b r₀ ℓ E r₀ x = 0 ∧
      projectedRepresentative b r₀ ℓ E x r₀ = 0 := by
  simp only [projectedRepresentative_apply,radicalProjection_radical r₀ ℓ hℓ,
    map_zero,LinearMap.zero_apply,and_self]

/-- Every quadratic and diagonal value is retained by the complement projection. -/
theorem radicalProjection_quadratic (E : QuadraticForm B V)
    (hEr : E r₀ = 0) (hEp : ∀ x, E.polarBilin r₀ x = 0) (x : V) :
    E (radicalProjection r₀ ℓ x) = E x := by
  have hp (a : B) : QuadraticMap.polar (E : V → B) x (a • r₀) = 0 := by
    change E.polarBilin x (a • r₀) = 0
    rw [map_smul]
    have h : E.polarBilin x r₀ = 0 := (QuadraticMap.polar_comm E x r₀).trans (hEp x)
    rw [h,smul_zero]
  rw [radicalProjection_apply,sub_eq_add_neg,← neg_smul,QuadraticMap.map_add E]
  simp only [QuadraticMap.map_smul,hEr,smul_zero,hp,add_zero]

theorem projectedRepresentative_self (E : QuadraticForm B V)
    (hEr : E r₀ = 0) (hEp : ∀ x, E.polarBilin r₀ x = 0) (x : V) :
    projectedRepresentative b r₀ ℓ E x x = E x := by
  change (E.toBilin b).toQuadraticMap (radicalProjection r₀ ℓ x) = E x
  rw [QuadraticMap.toQuadraticMap_toBilin]
  exact radicalProjection_quadratic r₀ ℓ E hEr hEp x

/-- Inverse auxiliary matrix solves the quadratic derivative. -/
def radicalDefectCorrection (E : QuadraticForm B V) : Matrix (Fin r) (Fin r) B :=
  (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q))⁻¹ *
    LinearMap.BilinForm.toMatrix b (projectedRepresentative b r₀ ℓ E)

theorem radicalDefectCorrection_pairing
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (E : QuadraticForm B V) (x y : V) :
    augmentedPolar ℓ Q x (Matrix.toLin b b (radicalDefectCorrection b Q r₀ ℓ E) y) =
      projectedRepresentative b r₀ ℓ E x y := by
  have h : LinearMap.BilinForm.compRight (augmentedPolar ℓ Q)
      (Matrix.toLin b b (radicalDefectCorrection b Q r₀ ℓ E)) =
        projectedRepresentative b r₀ ℓ E := by
    apply (LinearMap.BilinForm.toMatrix b).injective
    rw [LinearMap.BilinForm.toMatrix_compRight,LinearMap.toMatrix_toLin]
    change _ * (_⁻¹ * _) = _
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  exact congrArg (fun T : LinearMap.BilinForm B V => T x y) h

/-- The perturbation kills the radical exactly, before any square-zero assumption. -/
theorem radicalDefectCorrection_radical (hℓ : ℓ r₀ = 1) (E : QuadraticForm B V) :
    Matrix.toLin b b (radicalDefectCorrection b Q r₀ ℓ E) r₀ = 0 := by
  unfold radicalDefectCorrection projectedRepresentative
  rw [LinearMap.BilinForm.toMatrix_comp b b,
    Matrix.toLin_mul b b b,LinearMap.comp_apply,Matrix.toLin_mul b b b,LinearMap.comp_apply,
    Matrix.toLin_toMatrix b b,radicalProjection_radical r₀ ℓ hℓ,map_zero,map_zero]

theorem radicalDefectCorrection_functional
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (hℓ : ℓ r₀ = 1) (hr : r₀ ∈ LinearMap.ker Q.polarBilin)
    (E : QuadraticForm B V) (x : V) :
    ℓ (Matrix.toLin b b (radicalDefectCorrection b Q r₀ ℓ E) x) = 0 := by
  have h := radicalDefectCorrection_pairing b Q r₀ ℓ hu E r₀ x
  have hz (y : V) : Q.polarBilin r₀ y = 0 := LinearMap.congr_fun hr y
  simpa only [augmentedPolar_apply,hz,hℓ,one_mul,zero_add,
    (projectedRepresentative_radical b r₀ ℓ hℓ E x).1] using h

/-- The solver gives the entire quadratic derivative, including diagonals. -/
theorem radicalDefectCorrection_derivative
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (hℓ : ℓ r₀ = 1) (hr : r₀ ∈ LinearMap.ker Q.polarBilin)
    (E : QuadraticForm B V) (hEr : E r₀ = 0) (hEp : ∀ x, E.polarBilin r₀ x = 0)
    (x : V) : Q.polarBilin x (Matrix.toLin b b (radicalDefectCorrection b Q r₀ ℓ E) x) = E x := by
  have h := radicalDefectCorrection_pairing b Q r₀ ℓ hu E x x
  rw [augmentedPolar_apply,radicalDefectCorrection_functional b Q r₀ ℓ hu hℓ hr,
    mul_zero,add_zero,projectedRepresentative_self b r₀ ℓ E hEr hEp] at h
  exact h

/-- The projected coefficients stay in the ideal on all receiving rings. -/
theorem radicalDefectCorrection_mem (I : Ideal B) (E : QuadraticForm B V)
    (hE : ∀ x, E x ∈ I) (i j : Fin r) : radicalDefectCorrection b Q r₀ ℓ E i j ∈ I := by
  apply NaiveOrthogonal.matrix_mul_mem_right I
  intro a c
  unfold projectedRepresentative
  rw [LinearMap.BilinForm.toMatrix_comp b b]
  let p := LinearMap.toMatrix b b (radicalProjection r₀ ℓ)
  change (∑ d : Fin r, (pᵀ * LinearMap.BilinForm.toMatrix b (E.toBilin b)) a d * p d c) ∈ I
  apply I.sum_mem
  intro d _
  apply I.mul_mem_right
  exact NaiveOrthogonal.matrix_mul_mem_right I _ _ (quadraticDefect_toBilin_mem b I E hE) a d

/-- The entire correction matrix reduces to the identity. -/
theorem radicalDefectCorrection_reduction (I : Ideal B) (E : QuadraticForm B V)
    (hE : ∀ x, E x ∈ I) :
    (1-radicalDefectCorrection b Q r₀ ℓ E).map (Ideal.Quotient.mk I) = 1 := by
  have hz : (radicalDefectCorrection b Q r₀ ℓ E).map (Ideal.Quotient.mk I) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (radicalDefectCorrection_mem b Q r₀ ℓ I E hE i j)
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),hz,sub_zero]

/-- Both inverse matrices remain visible, including on the zero ring. -/
theorem radicalDefectCorrection_inverse (I : Ideal B) (hI : I^2=⊥)
    (E : QuadraticForm B V) (hE : ∀ x, E x ∈ I) :
    (1-radicalDefectCorrection b Q r₀ ℓ E)*(1+radicalDefectCorrection b Q r₀ ℓ E)=1 ∧
      (1+radicalDefectCorrection b Q r₀ ℓ E)*(1-radicalDefectCorrection b Q r₀ ℓ E)=1 := by
  let N := radicalDefectCorrection b Q r₀ ℓ E
  have hN : ∀ i j, N i j ∈ I := radicalDefectCorrection_mem b Q r₀ ℓ I E hE
  have hNN : N*N=0 := NaiveOrthogonal.matrix_mul_eq_zero_of_squareZero I hI N N hN hN
  constructor
  · change (1-N)*(1+N)=1
    calc
      (1-N)*(1+N)=1-N*N := by noncomm_ring
      _ = 1 := by rw [hNN,sub_zero]
  · change (1+N)*(1-N)=1
    calc
      (1+N)*(1-N)=1-N*N := by noncomm_ring
      _ = 1 := by rw [hNN,sub_zero]

/-- The correction fixes r0 exactly and corrects every quadratic vector equation. -/
theorem squareZero_radicalDefectCorrection (I : Ideal B) (hI : I^2=⊥)
    (hu : IsUnit (LinearMap.BilinForm.toMatrix b (augmentedPolar ℓ Q)).det)
    (hℓ : ℓ r₀ = 1) (hr : r₀ ∈ LinearMap.ker Q.polarBilin)
    (E : QuadraticForm B V) (hE : ∀ x, E x ∈ I)
    (hEr : E r₀ = 0) (hEp : ∀ x, E.polarBilin r₀ x = 0) :
    Matrix.toLin b b (1-radicalDefectCorrection b Q r₀ ℓ E) r₀ = r₀ ∧
      ∀ x, Q (Matrix.toLin b b (1-radicalDefectCorrection b Q r₀ ℓ E) x) = Q x-E x := by
  constructor
  · rw [map_sub,LinearMap.sub_apply,Matrix.toLin_one,LinearMap.id_apply,
      radicalDefectCorrection_radical b Q r₀ ℓ hℓ E,sub_zero]
  · intro x
    let N := radicalDefectCorrection b Q r₀ ℓ E
    have hN : ∀ i j, (-N) i j ∈ I := fun i j => I.neg_mem
      (radicalDefectCorrection_mem b Q r₀ ℓ I E hE i j)
    change Q (Matrix.toLin b b (1-N) x) = _
    rw [sub_eq_add_neg,squareZero_identity_quadratic b Q I hI (-N) hN,
      map_neg,LinearMap.neg_apply,map_neg,
      radicalDefectCorrection_derivative b Q r₀ ℓ hu hℓ hr E hEr hEp]
    exact (sub_eq_add_neg _ _).symm
end DefectSolver

end LocalDensityMass.QuadraticOrthogonal
