import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-! Scalar extension of free quadratic forms without inverting two, and of
heterogeneous scalar-valued bilinear pairings. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.ScalarExtension
variable {A T M N : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Extend a pairing with different left and right modules by the tensor universal property. -/
def pairing (b : M →ₗ[A] N →ₗ[A] A) : (T ⊗[A] M) →ₗ[T] (T ⊗[A] N) →ₗ[T] T :=
  AlgebraTensorModule.lift <| LinearMap.toSpanSingleton T _
    ({ toFun := fun m => (AlgebraTensorModule.rid A T T).toLinearMap ∘ₗ
          (b m).baseChange T
       map_add' := by intros; ext; simp [LinearMap.baseChange_add]
       map_smul' := by intros; ext; simp [LinearMap.baseChange_smul, smul_tmul', AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm] } :
      M →ₗ[A] (T ⊗[A] N) →ₗ[T] T)

@[simp] theorem pairing_tmul (b : M →ₗ[A] N →ₗ[A] A) (s t : T) (m : M) (n : N) :
    pairing (T := T) b (s ⊗ₜ m) (t ⊗ₜ n) = algebraMap A T (b m n) * s * t := by
  simp [pairing, Algebra.smul_def]
  ring

variable {U : Type*} [CommRing U] [Algebra A U]

/-- The coefficient homomorphism acting on the literal tensor module. -/
def map (φ : T →ₐ[A] U) : T ⊗[A] M →ₗ[A] U ⊗[A] M :=
  φ.toLinearMap.rTensor M

@[simp] theorem map_tmul (φ : T →ₐ[A] U) (t : T) (m : M) :
    map φ (t ⊗ₜ m) = φ t ⊗ₜ m := rfl

theorem map_smul (φ : T →ₐ[A] U) (t : T) (x : T ⊗[A] M) :
    map φ (t • x) = φ t • map φ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [map]
  | tmul s m => simp [smul_tmul', map_tmul, smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy, map_add]

/-- Heterogeneous pairings commute with any coefficient algebra homomorphism. -/
theorem pairing_natural (φ : T →ₐ[A] U) (b : M →ₗ[A] N →ₗ[A] A)
    (x : T ⊗[A] M) (y : T ⊗[A] N) :
    pairing (T := U) b (map φ x) (map φ y) = φ (pairing (T := T) b x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [map]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul t m =>
    induction y using TensorProduct.induction_on with
    | zero => simp [map]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s n => simp [φ.commutes]

/-- Ordinary bilinear base change commutes with any coefficient algebra homomorphism. -/
theorem bilinear_natural (φ : T →ₐ[A] U) (b : LinearMap.BilinForm A M)
    (x y : T ⊗[A] M) :
    b.baseChange U (map φ x) (map φ y) = φ (b.baseChange T x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [map]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul t m =>
    induction y using TensorProduct.induction_on with
    | zero => simp [map]
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s n => simp [Algebra.smul_def, φ.commutes]

variable [Module.Free A M]
/-- A bilinear polynomial representing the quadratic form; not necessarily symmetric. -/
def representative (q : QuadraticForm A M) : LinearMap.BilinForm A M :=
  Classical.choose (LinearMap.BilinMap.toQuadraticMap_surjective q)

theorem representative_spec (q : QuadraticForm A M) :
    (representative q).toQuadraticMap = q :=
  Classical.choose_spec (LinearMap.BilinMap.toQuadraticMap_surjective q)

/-- Extend the quadratic polynomial using a bilinear representative, without division by two. -/
def quadratic (q : QuadraticForm A M) : QuadraticForm T (T ⊗[A] M) :=
  ((representative q).baseChange T).toQuadraticMap

@[simp] theorem quadratic_tmul (q : QuadraticForm A M) (t : T) (m : M) :
    quadratic (T := T) q (t ⊗ₜ m) = algebraMap A T (q m) * t * t := by
  have hm := congrArg (fun Q : QuadraticForm A M => Q m) (representative_spec q)
  simpa [quadratic, LinearMap.BilinMap.toQuadraticMap_apply, Algebra.smul_def,
    mul_assoc] using congrArg (fun a : A => algebraMap A T a * t * t) hm

/-- The extension is independent of every choice of representing bilinear polynomial. -/
theorem quadratic_eq_of_representative (q : QuadraticForm A M)
    (b : LinearMap.BilinForm A M) (hb : b.toQuadraticMap = q) :
    quadratic (T := T) q = (b.baseChange T).toQuadraticMap := by
  apply baseChange_ext
  intro m
  have hm := congrArg (fun Q : QuadraticForm A M => Q m) hb
  simp only [quadratic_tmul, mul_one, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  exact congrArg (algebraMap A T) hm.symm
/-- Polarization commutes with this extension without assuming invertibility of two. -/
theorem quadratic_polar (q : QuadraticForm A M) :
    (quadratic (T := T) q).polarBilin = LinearMap.BilinForm.baseChange T q.polarBilin := by
  apply AlgebraTensorModule.ext
  intro s x
  apply AlgebraTensorModule.ext
  intro t y
  have hb : representative q x y + representative q y x = q.polarBilin x y := by
    have hp : representative q x y + representative q y x =
        (representative q).toQuadraticMap.polarBilin x y := by
      simpa only [QuadraticMap.polarBilin_apply_apply] using
        (LinearMap.BilinMap.polar_toQuadraticMap (B := representative q) x y).symm
    exact hp.trans (congrArg (fun Q : QuadraticForm A M => Q.polarBilin x y)
      (representative_spec q))
  simp only [quadratic, QuadraticMap.polarBilin_apply_apply,
    LinearMap.BilinMap.polar_toQuadraticMap, LinearMap.BilinForm.baseChange_tmul,
    Algebra.smul_def]
  simp only [QuadraticMap.polarBilin_apply_apply] at hb
  rw [← hb, map_add]
  ring

/-- The quadratic polynomial is natural even when two vanishes in the target. -/
theorem quadratic_natural (φ : T →ₐ[A] U) (q : QuadraticForm A M)
    (x : T ⊗[A] M) :
    quadratic (T := U) q (map φ x) = φ (quadratic (T := T) q x) :=
  bilinear_natural φ (representative q) x x
end LocalDensityMass.ScalarExtension
