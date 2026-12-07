import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalCotangent

/-! Epsilon extraction retains the whole quadratic derivative, including
all diagonal conditions, on the same scalar-extended module. -/
noncomputable section
open scoped TensorProduct
open Module TrivSqZeroExt
namespace LocalDensityMass.QuadraticOrthogonal
universe u
section DerivativeForm
variable {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
  {r : ℕ} (b : Basis (Fin r) B V) (Q : QuadraticForm B V)

/-- The full derivative in x is a quadratic form, not just its off-diagonal data. -/
def identityQuadraticDerivativeForm (N : Matrix (Fin r) (Fin r) B) : QuadraticForm B V :=
  LinearMap.BilinMap.toQuadraticMap
  ({ toFun := fun x => (Q.polarBilin x).comp (Matrix.toLin b b N)
     map_add' := by intros; ext; simp
     map_smul' := by intros; ext; simp } : LinearMap.BilinForm B V)
end DerivativeForm

variable {A M K : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [CommRing K] [Algebra A K] {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- The epsilon multiplication, without treating inr as a ring homomorphism. -/
theorem epsilon_mul_inl (a : K) : (inr (1 : K) : DualNumber K) * inl a = inr a := by
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]

/-- Coefficient-wise inclusion is epsilon times the genuine scalar ring inclusion. -/
theorem matrix_inr_eq_epsilon (N : Matrix (Fin r) (Fin r) K) :
    N.map (inr : K → DualNumber K) =
      (inr (1 : K) : DualNumber K) • N.map (inl : K → DualNumber K) := by
  apply Matrix.ext
  intro i j
  change inr (N i j) = (inr (1 : K) : DualNumber K) * inl (N i j)
  exact (epsilon_mul_inl (N i j)).symm

/-- The polar derivative on pure tensors extracts its same K-coefficient. -/
theorem dualQuadraticDerivative_inr_tmul (N : Matrix (Fin r) (Fin r) K) (x : M) :
    (ScalarExtension.quadratic (T := DualNumber K) Q).polarBilin (1 ⊗ₜ[A] x)
      (Matrix.toLin (b.baseChange (DualNumber K)) (b.baseChange (DualNumber K))
        (N.map inr) (1 ⊗ₜ[A] x)) =
      inr ((ScalarExtension.quadratic (T := K) Q).polarBilin (1 ⊗ₜ[A] x)
        (Matrix.toLin (b.baseChange K) (b.baseChange K) N (1 ⊗ₜ[A] x))) := by
  have h := ScalarExtension.bilinear_natural (inlAlgHom A K K) Q.polarBilin
    (1 ⊗ₜ[A] x) (Matrix.toLin (b.baseChange K) (b.baseChange K) N (1 ⊗ₜ[A] x))
  rw [← ScalarExtension.quadratic_polar, ← ScalarExtension.quadratic_polar] at h
  rw [action_natural_tmul] at h
  simp only [ScalarExtension.map_tmul, map_one] at h
  change (ScalarExtension.quadratic (T := DualNumber K) Q).polarBilin (1 ⊗ₜ[A] x)
    (Matrix.toLin (b.baseChange (DualNumber K)) (b.baseChange (DualNumber K))
      (N.map (inl : K → DualNumber K)) (1 ⊗ₜ[A] x)) =
      inl ((ScalarExtension.quadratic (T := K) Q).polarBilin (1 ⊗ₜ[A] x)
        (Matrix.toLin (b.baseChange K) (b.baseChange K) N (1 ⊗ₜ[A] x))) at h
  rw [matrix_inr_eq_epsilon, map_smul, LinearMap.smul_apply, map_smul]
  change (inr (1 : K) : DualNumber K) * _ = _
  rw [h]
  exact epsilon_mul_inl _

/-- ALL dual-number vectors, not merely pure tensors or field points, retain the
same full quadratic derivative kernel. Quadratic base-change extensionality is used. -/
theorem dualQuadraticDerivative_zero_iff (N : Matrix (Fin r) (Fin r) K) :
    (∀ x : DualNumber K ⊗[A] M,
      (ScalarExtension.quadratic (T := DualNumber K) Q).polarBilin x
        (Matrix.toLin (b.baseChange (DualNumber K)) (b.baseChange (DualNumber K))
          (N.map inr) x) = 0) ↔
    ∀ x : K ⊗[A] M, (ScalarExtension.quadratic (T := K) Q).polarBilin x
      (Matrix.toLin (b.baseChange K) (b.baseChange K) N x) = 0 := by
  constructor
  · intro h
    have he : identityQuadraticDerivativeForm (b.baseChange K)
        (ScalarExtension.quadratic (T := K) Q) N = 0 := by
      apply baseChange_ext
      intro x
      change (ScalarExtension.quadratic (T := K) Q).polarBilin (1 ⊗ₜ[A] x)
        (Matrix.toLin (b.baseChange K) (b.baseChange K) N (1 ⊗ₜ[A] x)) = 0
      have hx := h (1 ⊗ₜ[A] x)
      rw [dualQuadraticDerivative_inr_tmul] at hx
      exact congrArg TrivSqZeroExt.snd hx
    intro x
    exact congrArg (fun q : QuadraticForm K (K ⊗[A] M) => q x) he
  · intro h
    have he : identityQuadraticDerivativeForm (b.baseChange (DualNumber K))
        (ScalarExtension.quadratic (T := DualNumber K) Q) (N.map inr) = 0 := by
      apply baseChange_ext
      intro x
      change (ScalarExtension.quadratic (T := DualNumber K) Q).polarBilin (1 ⊗ₜ[A] x)
        (Matrix.toLin (b.baseChange (DualNumber K)) (b.baseChange (DualNumber K))
          (N.map inr) (1 ⊗ₜ[A] x)) = 0
      rw [dualQuadraticDerivative_inr_tmul, h]
      exact inr_zero K
    intro x
    exact congrArg (fun q : QuadraticForm (DualNumber K) (DualNumber K ⊗[A] M) => q x) he

/-- Both matrix maps are snd/inr, retaining every coefficient and every vector. -/
def dualTangentKernelEquiv :
    (squareZeroIdentityTangentSubmodule b Q (DualNumberTangent.ideal K)).restrictScalars K ≃ₗ[K]
      LinearMap.ker (identityQuadraticDerivativeLinear (b.baseChange K)
        (ScalarExtension.quadratic (T := K) Q)) where
  toFun N := ⟨N.val.map snd, by
    have he : (N.val.map snd).map (inr : K → DualNumber K) = N.val := by
      apply Matrix.ext
      intro i j
      apply TrivSqZeroExt.ext
      · exact ((DualNumberTangent.mem_ideal K _).mp (N.property.1 i j)).symm
      · rfl
    have h : ∀ x : K ⊗[A] M, (ScalarExtension.quadratic (T := K) Q).polarBilin x
        (Matrix.toLin (b.baseChange K) (b.baseChange K) (N.val.map snd) x) = 0 := by
      apply (dualQuadraticDerivative_zero_iff b Q (N.val.map snd)).mp
      rw [he]
      exact N.property.2
    exact funext h⟩
  invFun N := ⟨N.val.map inr, by
    refine ⟨fun i j => ?_, ?_⟩
    · exact (DualNumberTangent.mem_ideal K _).mpr rfl
    · exact (dualQuadraticDerivative_zero_iff b Q N.val).mpr (fun x => congrFun N.property x)⟩
  left_inv N := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · exact ((DualNumberTangent.mem_ideal K _).mp (N.property.1 i j)).symm
    · rfl
  right_inv N := by apply Subtype.ext; ext i j; simp
  map_add' N P := by apply Subtype.ext; rfl
  map_smul' c N := by apply Subtype.ext; rfl

/-- The scalar identity cotangent dual is the full quadratic derivative
kernel on the same K tensor_A M. No rank, smoothness or dimension certificate. -/
def identityCotangentDualKernelEquiv :
    letI := identityPointAlgebra b Q K
    letI := identityPointTower b Q K
    ((K ⊗[Ring b Q] Ω[Ring b Q⁄A]) →ₗ[K] K) ≃ₗ[K]
      LinearMap.ker (identityQuadraticDerivativeLinear (b.baseChange K)
        (ScalarExtension.quadratic (T := K) Q)) := by
  letI := identityPointAlgebra b Q K
  letI := identityPointTower b Q K
  exact (identityCotangentDualEpsilonEquiv b Q).trans (dualTangentKernelEquiv b Q)
end LocalDensityMass.QuadraticOrthogonal
