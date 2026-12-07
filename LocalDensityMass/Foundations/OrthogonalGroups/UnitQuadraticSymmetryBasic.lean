import LocalDensityMass.Foundations.OrthogonalGroups.CharacteristicTwoSymmetry
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointNaturalityBasic

/-! Exact existing unit-symmetry statements and proofs, with a focused import closure. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.Quadratic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V) (v : V) (c : R)

/-- The inverse norm is a scalar, with its equation kept separately. -/
def unitSymmetryLinear : V →ₗ[R] V where
  toFun x := x + (c * QuadraticMap.polar Q x v) • v
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left,mul_add,add_smul]; abel
  map_smul' a x := by
    simp only [QuadraticMap.polar_smul_left,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]
    rw [mul_left_comm]

@[simp] theorem unitSymmetryLinear_apply (x : V) :
    unitSymmetryLinear Q v c x = x + (c * QuadraticMap.polar Q x v) • v := rfl

/-- The universal symmetry is its inverse, without a reducedness premise. -/
theorem unitSymmetryLinear_involutive (h2 : (2 : R) = 0) :
    Function.Involutive (unitSymmetryLinear Q v c) := by
  have hv : QuadraticMap.polar Q v v = 0 := by
    rw [QuadraticMap.polar_self,nsmul_eq_mul]
    change (2 : R) * Q v = 0
    rw [h2,zero_mul]
  intro x
  simp only [unitSymmetryLinear_apply,QuadraticMap.polar_add_left,
    QuadraticMap.polar_smul_left,hv,smul_zero,add_zero]
  rw [add_assoc,← add_smul,← two_mul,h2,zero_mul,zero_smul,add_zero]

/-- Entire quadratic preservation uses the inverse-norm equation. -/
theorem unitSymmetryLinear_quadratic (h2 : (2 : R) = 0) (hc : c * Q v = 1) (x : V) :
    Q (unitSymmetryLinear Q v c x) = Q x := by
  rw [unitSymmetryLinear_apply,QuadraticMap.map_add Q,Q.map_smul,
    QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  linear_combination (c * QuadraticMap.polar Q x v ^ 2) * hc +
    (c * QuadraticMap.polar Q x v ^ 2) * h2

/-- Whole isometry over every receiving algebra, including zero and
nonreduced rings, with both inverse actions given by the same formula. -/
def unitSymmetryIsometry (h2 : (2 : R) = 0) (hc : c * Q v = 1) : Q.IsometryEquiv Q where
  toLinearEquiv :=
    { toLinearMap := unitSymmetryLinear Q v c
      invFun := unitSymmetryLinear Q v c
      left_inv := unitSymmetryLinear_involutive Q v c h2
      right_inv := unitSymmetryLinear_involutive Q v c h2 }
  map_app' := unitSymmetryLinear_quadratic Q v c h2 hc

end LocalDensityMass.Quadratic

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {k M T U : Type u} [Field k] [CharP k 2]
  [AddCommGroup M] [Module k M] [Module.Free k M]
  {r : ℕ} (b : Basis (Fin r) k M) (Q : QuadraticForm k M)
  [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

include k in
/-- Characteristic two survives in every algebra, including the zero algebra. -/
theorem scalar_two_eq_zero : (2 : T) = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap k T) h

omit [CharP k 2] in
/-- Whole polar scalar naturality, with no receiving reducedness or flatness. -/
theorem scalar_polar_natural (φ : T →ₐ[k] U) (x y : T ⊗[k] M) :
    QuadraticMap.polar (ScalarExtension.quadratic (T := U) Q)
      (ScalarExtension.map φ x) (ScalarExtension.map φ y) =
      φ (QuadraticMap.polar (ScalarExtension.quadratic (T := T) Q) x y) := by
  simp only [QuadraticMap.polar,← map_add,ScalarExtension.quadratic_natural,map_sub]

/-- The universal symmetry point retains both matrix arrays. -/
def unitSymmetryPoint (v : T ⊗[k] M) (c : T)
    (hc : c * ScalarExtension.quadratic (T := T) Q v = 1) : pointGroup b Q T :=
  isometryPoint b Q (Quadratic.unitSymmetryIsometry _ v c (scalar_two_eq_zero (k := k)) hc)

/-- Every field specialization of the universal unit-norm symmetry is
the symmetry, with both forward/inverse arrays reflected. -/
theorem unitSymmetryPoint_field (K : Type u) [Field K] [Algebra k K] [CharP K 2]
    (φ : T →ₐ[k] K) (v : T ⊗[k] M) (c : T)
    (hc : c * ScalarExtension.quadratic (T := T) Q v = 1)
    (hv : ScalarExtension.quadratic (T := K) Q (ScalarExtension.map φ v) ≠ 0) :
    pointMap b Q φ (unitSymmetryPoint b Q v c hc) =
      symmetryPoint b Q (ScalarExtension.map φ v) hv := by
  have hi : φ c * ScalarExtension.quadratic (T := K) Q (ScalarExtension.map φ v) = 1 := by
    rw [ScalarExtension.quadratic_natural,← map_mul,hc,map_one]
  have hci : φ c = 1 / ScalarExtension.quadratic (T := K) Q (ScalarExtension.map φ v) :=
    (eq_div_iff hv).mpr hi
  apply isometryPoint_natural
  intro z
  change ScalarExtension.map φ (z + (c * QuadraticMap.polar (ScalarExtension.quadratic Q) z v) • v) =
    ScalarExtension.map φ z + (QuadraticMap.polar (ScalarExtension.quadratic Q)
      (ScalarExtension.map φ z) (ScalarExtension.map φ v) /
        ScalarExtension.quadratic Q (ScalarExtension.map φ v)) • ScalarExtension.map φ v
  rw [map_add,ScalarExtension.map_smul,map_mul,← scalar_polar_natural Q,hci]
  congr 2
  ring

end LocalDensityMass.QuadraticOrthogonal
