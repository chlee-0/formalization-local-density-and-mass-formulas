import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The normalized reflection over every commutative A-algebra.
Division takes place in A before scalar extension. No cancellation in T is used. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- Integral one-sided h/π^i, linear in both arguments before base change. -/
def normalizedReflectionPairing : (Fin n → A) →ₗ[A] L.normLattice π i →ₗ[A] A :=
  LinearMap.flip
    { toFun := L.reflectionPairing π i hπ
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro x
        apply mul_left_cancel₀ (pow_ne_zero i hπ)
        change π^i * L.reflectionPairingValue π i (v+w) x =
          π^i * (L.reflectionPairingValue π i v x + L.reflectionPairingValue π i w x)
        rw [mul_add, L.reflectionPairingValue_spec, L.reflectionPairingValue_spec,
          L.reflectionPairingValue_spec]
        simp
      map_smul' := by
        intro a v
        apply LinearMap.ext
        intro x
        apply mul_left_cancel₀ (pow_ne_zero i hπ)
        change π^i * L.reflectionPairingValue π i (a • v) x =
          π^i * (a * L.reflectionPairingValue π i v x)
        rw [mul_left_comm, L.reflectionPairingValue_spec,
          L.reflectionPairingValue_spec]
        simp }

omit [CharZero A] in
theorem normalizedReflectionPairing_spec (x : Fin n → A) (v : L.normLattice π i) :
    π^i * L.normalizedReflectionPairing π i hπ x v = L.h x v := by
  exact (L.reflectionPairingValue_spec π i v x).trans (L.h_symmetric.eq v x)

omit [CharZero A] in
theorem normalizedReflectionPairing_diagonal (v : L.normLattice π i) :
    L.normalizedReflectionPairing π i hπ v v = 2 * L.integralQValue π i v := by
  apply mul_left_cancel₀ (pow_ne_zero i hπ)
  rw [L.normalizedReflectionPairing_spec]
  change L.Q v = π^i * (2 * L.integralQValue π i v)
  rw [← L.integralQValue_spec π i v]
  ring

variable {T : Type*} [CommRing T] [Algebra A T]
/-- The literal tensor inclusion; injectivity is not required for an arbitrary algebra. -/
def tensorNormInclusion : T ⊗[A] L.normLattice π i →ₗ[T] T ⊗[A] (Fin n → A) :=
  (L.normLattice π i).subtype.baseChange T

/-- H extended as a bilinear form, including algebras of characteristic two. -/
def tensorPairing : LinearMap.BilinForm T (T ⊗[A] (Fin n → A)) := L.h.baseChange T

/-- The one-sided pairing is normalized over A, then extended to T. -/
def tensorNormalizedPairing : (T ⊗[A] (Fin n → A)) →ₗ[T]
    (T ⊗[A] L.normLattice π i) →ₗ[T] T :=
  ScalarExtension.pairing (L.normalizedReflectionPairing π i hπ)

variable [IsDiscreteValuationRing A]
/-- Genuine extension of q_i=Q/(2π^i), not division of a T-valued quadratic form. -/
def tensorNormalizedQuadratic : QuadraticForm T (T ⊗[A] L.normLattice π i) :=
  ScalarExtension.quadratic (L.integralQuadratic π i hπ)

@[simp] theorem tensorNormalizedQuadratic_tmul (t : T) (v : L.normLattice π i) :
    L.tensorNormalizedQuadratic π i hπ (t ⊗ₜ v) =
      algebraMap A T (L.integralQValue π i v) * t * t := by
  simp [tensorNormalizedQuadratic, L.integralQuadratic_apply]

omit [CharZero A] [IsDiscreteValuationRing A] in
/-- A polynomial identity, with no division or cancellation in T. -/
theorem tensorNormalizedPairing_spec (x : T ⊗[A] (Fin n → A))
    (w : T ⊗[A] L.normLattice π i) :
    algebraMap A T (π^i) * L.tensorNormalizedPairing π i hπ x w =
      L.tensorPairing (T := T) x (L.tensorNormInclusion π i w) := by
  have he : (algebraMap A T (π^i)) • L.tensorNormalizedPairing π i hπ =
      (L.tensorPairing (T := T)).compl₁₂ LinearMap.id (L.tensorNormInclusion π i) := by
    apply AlgebraTensorModule.ext
    intro s x
    apply AlgebraTensorModule.ext
    intro t v
    simp only [tensorNormalizedPairing, ScalarExtension.pairing_tmul,
      tensorNormInclusion, LinearMap.baseChange_tmul, tensorPairing,
      LinearMap.BilinForm.baseChange_tmul, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply, LinearMap.id_apply, Algebra.smul_def, Algebra.algebraMap_self_apply]
    calc
      _ = (algebraMap A T (π^i) *
          algebraMap A T (L.normalizedReflectionPairing π i hπ x v)) * (s*t) := by ring
      _ = _ := by rw [← map_mul, L.normalizedReflectionPairing_spec]; rfl
  exact congrArg (fun b => b x w) he

/-- The diagonal normalized-pairing identity is extended as a quadratic polynomial. -/
theorem tensorNormalizedPairing_diagonal (w : T ⊗[A] L.normLattice π i) :
    L.tensorNormalizedPairing π i hπ (L.tensorNormInclusion π i w) w =
      2 * L.tensorNormalizedQuadratic π i hπ w := by
  have he : LinearMap.BilinMap.toQuadraticMap
      ((L.tensorNormalizedPairing (T := T) π i hπ).compl₁₂
        (L.tensorNormInclusion π i) LinearMap.id) =
      (2 : T) • L.tensorNormalizedQuadratic π i hπ := by
    apply baseChange_ext
    intro v
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.compl₁₂_apply,
      LinearMap.id_apply, tensorNormInclusion, LinearMap.baseChange_tmul,
      tensorNormalizedPairing, ScalarExtension.pairing_tmul,
      tensorNormalizedQuadratic_tmul, QuadraticMap.smul_apply, smul_eq_mul, mul_one]
    change algebraMap A T (L.normalizedReflectionPairing π i hπ v v) = _
    rw [L.normalizedReflectionPairing_diagonal, map_mul, map_ofNat]
  exact congrArg (fun q => q w) he

theorem tensorNormInclusion_self (w : T ⊗[A] L.normLattice π i) :
    L.tensorPairing (T := T) (L.tensorNormInclusion π i w) (L.tensorNormInclusion π i w) =
      2 * algebraMap A T (π^i) * L.tensorNormalizedQuadratic π i hπ w := by
  rw [← L.tensorNormalizedPairing_spec π i hπ,
    L.tensorNormalizedPairing_diagonal π i hπ]
  ring

/-- A point of the source principal open D(q_i): a tensor vector with unit norm. -/
structure TensorReflectionPoint (T : Type*) [CommRing T] [Algebra A T] where
  vector : T ⊗[A] L.normLattice π i
  normUnit : Tˣ
  norm_eq : (normUnit : T) = L.tensorNormalizedQuadratic π i hπ vector

variable (p : L.TensorReflectionPoint π i hπ T)

/-- The source coefficient b_i(x,w)/q_i(w), using only the inverse unit. -/
def tensorReflectionCoefficient : (T ⊗[A] (Fin n → A)) →ₗ[T] T :=
  (↑(p.normUnit⁻¹) : T) • (L.tensorNormalizedPairing π i hπ).flip p.vector

theorem tensorReflectionCoefficient_self :
    L.tensorReflectionCoefficient π i hπ p (L.tensorNormInclusion π i p.vector) = 2 := by
  change (↑(p.normUnit⁻¹) : T) *
    L.tensorNormalizedPairing π i hπ (L.tensorNormInclusion π i p.vector) p.vector = 2
  rw [L.tensorNormalizedPairing_diagonal, ← p.norm_eq]
  calc
    _ = 2 * ((↑(p.normUnit⁻¹) : T) * ↑p.normUnit) := by ring
    _ = 2 := by rw [p.normUnit.inv_mul, mul_one]

theorem tensorReflectionCoefficient_spec (x : T ⊗[A] (Fin n → A)) :
    algebraMap A T (π^i) * (p.normUnit : T) *
        L.tensorReflectionCoefficient π i hπ p x =
      L.tensorPairing (T := T) x (L.tensorNormInclusion π i p.vector) := by
  change algebraMap A T (π^i) * (p.normUnit : T) *
    ((↑(p.normUnit⁻¹) : T) * L.tensorNormalizedPairing π i hπ x p.vector) = _
  calc
    _ = algebraMap A T (π^i) * ((p.normUnit : T) * ↑(p.normUnit⁻¹)) *
        L.tensorNormalizedPairing π i hπ x p.vector := by ring
    _ = _ := by rw [p.normUnit.mul_inv, mul_one,
      L.tensorNormalizedPairing_spec]

/-- The reflection polynomial over an arbitrary A-algebra. -/
def tensorReflectionLinear : Module.End T (T ⊗[A] (Fin n → A)) :=
  LinearMap.id - (L.tensorReflectionCoefficient π i hπ p).smulRight
    (L.tensorNormInclusion π i p.vector)

@[simp] theorem tensorReflectionLinear_apply (x : T ⊗[A] (Fin n → A)) :
    L.tensorReflectionLinear π i hπ p x =
      x - L.tensorReflectionCoefficient π i hπ p x •
        L.tensorNormInclusion π i p.vector := rfl

theorem tensorReflectionLinear_involutive :
    Function.Involutive (L.tensorReflectionLinear π i hπ p) := by
  intro x
  simp only [tensorReflectionLinear_apply, map_sub, map_smul,
    L.tensorReflectionCoefficient_self]
  module

/-- H is preserved even if 2 or π vanishes in T. -/
theorem tensorReflectionLinear_pairing (x y : T ⊗[A] (Fin n → A)) :
    L.tensorPairing (T := T) (L.tensorReflectionLinear π i hπ p x)
        (L.tensorReflectionLinear π i hπ p y) = L.tensorPairing x y := by
  have hx := L.tensorReflectionCoefficient_spec π i hπ p x
  have hy := L.tensorReflectionCoefficient_spec π i hπ p y
  have hvv := L.tensorNormInclusion_self π i hπ p.vector
  rw [← p.norm_eq] at hvv
  rw [tensorReflectionLinear_apply, tensorReflectionLinear_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange T
      (LinearMap.BilinForm.isSymm_iff.mp L.h_symmetric))
  change (L.tensorPairing (T := T)).IsSymm at hs
  rw [hs.eq (L.tensorNormInclusion π i p.vector) y, ← hx, ← hy, hvv]
  ring

/-- A tensor linear automorphism in the naive h orthogonal group. -/
def tensorReflection : (T ⊗[A] (Fin n → A)) ≃ₗ[T] (T ⊗[A] (Fin n → A)) where
  toLinearMap := L.tensorReflectionLinear π i hπ p
  invFun := L.tensorReflectionLinear π i hπ p
  left_inv := L.tensorReflectionLinear_involutive π i hπ p
  right_inv := L.tensorReflectionLinear_involutive π i hπ p

/-- Q preservation follows from the stronger h equation. -/
theorem tensorReflection_quadratic (x : T ⊗[A] (Fin n → A)) :
    (L.tensorPairing (T := T)).toQuadraticMap (L.tensorReflection π i hπ p x) =
      (L.tensorPairing (T := T)).toQuadraticMap x :=
  L.tensorReflectionLinear_pairing π i hπ p x x

/-- The naive h point group, distinguished from a Q-only group in characteristic two. -/
def tensorOrthogonalGroup : Subgroup ((T ⊗[A] (Fin n → A)) ≃ₗ[T]
    (T ⊗[A] (Fin n → A))) where
  carrier := {e | ∀ x y, L.tensorPairing (e x) (e y) = L.tensorPairing x y}
  one_mem' x y := rfl
  mul_mem' {e f} he hf x y := by
    change L.tensorPairing (e (f x)) (e (f y)) = L.tensorPairing x y
    rw [he, hf]
  inv_mem' {e} he x y := by
    have h := he (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm

/-- Every unit-norm tensor vector supplies an h orthogonal element. -/
def tensorReflectionElement : L.tensorOrthogonalGroup (T := T) :=
  ⟨L.tensorReflection π i hπ p, L.tensorReflectionLinear_pairing π i hπ p⟩

variable {U : Type*} [CommRing U] [Algebra A U]

variable {L π i hπ} in
/-- Base change of a reflection-family point along an arbitrary A-algebra homomorphism. -/
def TensorReflectionPoint.map (φ : T →ₐ[A] U) : L.TensorReflectionPoint π i hπ U where
  vector := ScalarExtension.map φ p.vector
  normUnit := Units.map φ.toMonoidHom p.normUnit
  norm_eq := by
    change φ (p.normUnit : T) = _
    rw [p.norm_eq]
    exact (ScalarExtension.quadratic_natural φ (L.integralQuadratic π i hπ) p.vector).symm

omit [CharZero A] [IsDiscreteValuationRing A] in
theorem tensorNormInclusion_natural (φ : T →ₐ[A] U) (w : T ⊗[A] L.normLattice π i) :
    L.tensorNormInclusion π i (ScalarExtension.map φ w) =
      ScalarExtension.map φ (L.tensorNormInclusion π i w) :=
  (LinearMap.rTensor_baseChange φ w (L.normLattice π i).subtype).symm

theorem tensorReflectionCoefficient_natural (φ : T →ₐ[A] U)
    (x : T ⊗[A] (Fin n → A)) :
    L.tensorReflectionCoefficient π i hπ (p.map φ) (ScalarExtension.map φ x) =
      φ (L.tensorReflectionCoefficient π i hπ p x) := by
  change φ (↑(p.normUnit⁻¹) : T) *
      ScalarExtension.pairing (T := U) (L.normalizedReflectionPairing π i hπ)
        (ScalarExtension.map φ x) (ScalarExtension.map φ p.vector) =
    φ ((↑(p.normUnit⁻¹) : T) *
      ScalarExtension.pairing (T := T) (L.normalizedReflectionPairing π i hπ) x p.vector)
  rw [ScalarExtension.pairing_natural, map_mul]

/-- The reflection family commutes with arbitrary base change, without flatness. -/
theorem tensorReflection_natural (φ : T →ₐ[A] U) (x : T ⊗[A] (Fin n → A)) :
    L.tensorReflection π i hπ (p.map φ) (ScalarExtension.map φ x) =
      ScalarExtension.map φ (L.tensorReflection π i hπ p x) := by
  change ScalarExtension.map φ x -
      L.tensorReflectionCoefficient π i hπ (p.map φ) (ScalarExtension.map φ x) •
        L.tensorNormInclusion π i (ScalarExtension.map φ p.vector) =
    ScalarExtension.map φ (x - L.tensorReflectionCoefficient π i hπ p x •
      L.tensorNormInclusion π i p.vector)
  rw [map_sub, ScalarExtension.map_smul, L.tensorReflectionCoefficient_natural,
    L.tensorNormInclusion_natural]

/-- Pure base change of an existing integral reflection vector. -/
def tensorReflectionPointOfIntegral (v : L.normLattice π i)
    (hv : IsUnit (L.integralQValue π i v)) : L.TensorReflectionPoint π i hπ T where
  vector := (1 : T) ⊗ₜ v
  normUnit := Units.map (algebraMap A T).toMonoidHom hv.unit
  norm_eq := by simp

theorem tensorReflectionCoefficient_ofIntegral (v : L.normLattice π i)
    (hv : IsUnit (L.integralQValue π i v)) (x : Fin n → A) :
    L.tensorReflectionCoefficient π i hπ (L.tensorReflectionPointOfIntegral (T := T) π i hπ v hv)
        ((1 : T) ⊗ₜ x) = algebraMap A T (L.reflectionCoefficient π i hπ v hv x) := by
  change algebraMap A T (↑(hv.unit⁻¹) : A) *
    ScalarExtension.pairing (T := T) (L.normalizedReflectionPairing π i hπ)
      (1 ⊗ₜ x) (1 ⊗ₜ v) = _
  rw [ScalarExtension.pairing_tmul, mul_one, mul_one, ← map_mul]
  rfl

/-- The tensor family extends the integral reflection literally. -/
theorem tensorReflection_ofIntegral (v : L.normLattice π i)
    (hv : IsUnit (L.integralQValue π i v)) :
    L.tensorReflection π i hπ (L.tensorReflectionPointOfIntegral (T := T) π i hπ v hv) =
      (L.integralReflection π i hπ v hv).toLinearEquiv.baseChange A T _ _ := by
  apply LinearEquiv.toLinearMap_injective
  apply AlgebraTensorModule.ext
  intro t x
  have he : L.tensorReflectionLinear π i hπ
      (L.tensorReflectionPointOfIntegral (T := T) π i hπ v hv) (1 ⊗ₜ x) =
        (1 : T) ⊗ₜ (L.integralReflection π i hπ v hv x) := by
    rw [L.tensorReflectionLinear_apply, L.tensorReflectionCoefficient_ofIntegral]
    change (1 : T) ⊗ₜ x - algebraMap A T (L.reflectionCoefficient π i hπ v hv x) •
      (1 ⊗ₜ (v : Fin n → A)) = _
    rw [L.integralReflection_apply, tmul_sub, tmul_smul, IsScalarTower.algebraMap_smul]
  have h := congrArg (fun z => t • z) he
  change L.tensorReflectionLinear π i hπ
    (L.tensorReflectionPointOfIntegral (T := T) π i hπ v hv) (t ⊗ₜ x) =
      t ⊗ₜ (L.integralReflection π i hπ v hv x)
  rw [← map_smul] at h
  simpa only [smul_tmul', smul_eq_mul, mul_one] using h

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]

/-- Every nonzero residual factor gives an integral point of the reflection open. -/
theorem exists_unitNormalizedNorm_of_mem_residualIndices (D : DyadicBase A κ)
    (i : ℕ) (hi : i ∈ L.residualIndices D) :
    ∃ v : L.normLattice D.uniformizer i, IsUnit (L.integralQValue D.uniformizer i v) := by
  have hn : ∃ v : L.normLattice D.uniformizer i,
      D.reduction (L.integralQValue D.uniformizer i v) ≠ 0 := by
    by_contra h
    push_neg at h
    exact (L.mem_residualIndices D i).mp hi
      (L.residual_subsingleton_of_reduced_zero D i h)
  obtain ⟨v,hv⟩ := hn
  refine ⟨v, ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal, D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  exact hv

/-- Source R_i(T) is inhabited at every residual index by base changing an A-point. -/
theorem tensorReflectionPoint_nonempty (D : DyadicBase A κ)
    (i : ℕ) (hi : i ∈ L.residualIndices D) :
    Nonempty (L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T) := by
  obtain ⟨v,hv⟩ := L.exists_unitNormalizedNorm_of_mem_residualIndices D i hi
  exact ⟨L.tensorReflectionPointOfIntegral D.uniformizer i
    D.uniformizer_irreducible.ne_zero v hv⟩
end LocalDensityMass.BasedLattice
