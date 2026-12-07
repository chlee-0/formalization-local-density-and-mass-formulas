import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Bialgebra.Primitive

/-! The same base-changed bialgebra has no new primitive elements
when the primitive kernel is zero. All field-linear coefficient
functionals are used. No dimension,FT,reducedness or perfection assumption. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.PrimitiveBaseChange
open TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [Ring R] [Bialgebra k R]
  (S : Type u) [CommRing S] [Algebra k S]

/-- Relative tensor square, with both coefficient factors. -/
def flatten : (S ⊗[k] R) ⊗[S] (S ⊗[k] R) ≃ₗ[S] S ⊗[k] (R ⊗[k] R) :=
  (AlgebraTensorModule.tensorTensorTensorComm k S k S S S R R).symm ≪≫ₗ
    AlgebraTensorModule.congr (TensorProduct.lid S S) (LinearEquiv.refl k (R ⊗[k] R))

@[simp] theorem flatten_tmul (s t : S) (r q : R) :
    flatten R S ((s ⊗ₜ[k] r) ⊗ₜ[S] (t ⊗ₜ[k] q)) = (s*t) ⊗ₜ[k] (r ⊗ₜ[k] q) := by
  simp [flatten,smul_eq_mul]

/-- The entire coproduct becomes scalar extension of same delta. -/
theorem flatten_comul (x : S ⊗[k] R) :
    flatten R S (Coalgebra.comul (R := S) x) =
      TensorProduct.map LinearMap.id (Coalgebra.comul (R := k)) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s r =>
    change flatten R S ((AlgebraTensorModule.tensorTensorTensorComm k S k S S S R R)
      (((1:S) ⊗ₜ[S] s) ⊗ₜ[k] Coalgebra.comul (R := k) r)) = _
    rw [flatten,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    simp

def left : R →ₗ[k] R ⊗[k] R := (TensorProduct.mk k R R) 1
def right : R →ₗ[k] R ⊗[k] R := (TensorProduct.mk k R R).flip 1

/-- Receiving unit is retained,including the zero receiving algebra. -/
theorem flatten_left (x : S ⊗[k] R) :
    flatten R S (1 ⊗ₜ[S] x) = TensorProduct.map LinearMap.id (left R) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul s r =>
    change flatten R S (((1:S) ⊗ₜ[k] (1:R)) ⊗ₜ[S] (s ⊗ₜ[k] r)) = _
    simp [left]

theorem flatten_right (x : S ⊗[k] R) :
    flatten R S (x ⊗ₜ[S] 1) = TensorProduct.map LinearMap.id (right R) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
  | tmul s r =>
    change flatten R S ((s ⊗ₜ[k] r) ⊗ₜ[S] ((1:S) ⊗ₜ[k] (1:R))) = _
    simp [right]

/-- Precise primitive condition is the scalar-extended linear equation. -/
theorem primitive_iff (x : S ⊗[k] R) : Bialgebra.IsPrimitiveElem S x ↔
    TensorProduct.map LinearMap.id (Coalgebra.comul (R := k)) x =
      TensorProduct.map LinearMap.id (left R) x + TensorProduct.map LinearMap.id (right R) x := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  constructor
  · intro h
    have he := congrArg (flatten R S) h
    simpa only [map_add,flatten_comul,flatten_left,flatten_right] using he
  · intro h
    apply (flatten R S).injective
    simpa only [map_add,flatten_comul,flatten_left,flatten_right] using h

/-- ALL field-linear scalar coefficients,not algebra points of the receiver. -/
def slice {M : Type u} [AddCommGroup M] [Module k M] (φ : S →ₗ[k] k) :
    S ⊗[k] M →ₗ[k] M :=
  (FiniteCoordinateSubcomodule.slice φ).comp (TensorProduct.comm k S M).toLinearMap

@[simp] theorem slice_tmul {M : Type u} [AddCommGroup M] [Module k M]
    (φ : S →ₗ[k] k) (s : S) (m : M) : slice S φ (s ⊗ₜ[k] m) = φ s • m := by
  simp [slice,FiniteCoordinateSubcomodule.slice_tmul]

/-- Coefficient extraction commutes with every linear equation. -/
theorem slice_map {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (φ : S →ₗ[k] k) (f : M →ₗ[k] N) (x : S ⊗[k] M) :
    slice S φ (TensorProduct.map LinearMap.id f x) = f (slice S φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s m => simp

/-- Every coefficient of a primitive is a primitive. -/
theorem slice_primitive (x : S ⊗[k] R) (hx : Bialgebra.IsPrimitiveElem S x)
    (φ : S →ₗ[k] k) : Bialgebra.IsPrimitiveElem k (slice S φ x) := by
  have h := congrArg (slice S φ) ((primitive_iff R S x).mp hx)
  rw [map_add,slice_map,slice_map,slice_map] at h
  exact Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr h

/-- No new primitive after ANY scalar algebra extension,without finite dimension. -/
theorem eq_zero (hzero : ∀ r : R, Bialgebra.IsPrimitiveElem k r → r=0)
    (x : S ⊗[k] R) (hx : Bialgebra.IsPrimitiveElem S x) : x=0 := by
  apply (TensorProduct.comm k S R).injective
  rw [map_zero]
  apply AffineGroupCenter.tensor_eq_zero_of_slices
  intro φ
  exact hzero (slice S φ x) (slice_primitive R S x hx φ)

end LocalDensityMass.PrimitiveBaseChange
