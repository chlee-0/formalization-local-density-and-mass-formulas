import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointNaturalityBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalScheme

/-! The literal eq5a symmetry of an arbitrary characteristic-two quadratic form.
No polar nondegeneracy, parity or inverse-two premise is used. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (v : V)

/-- The literal residual symmetry coefficient and whole linear action. -/
def symmetryLinear : V →ₗ[K] V where
  toFun x := x + (QuadraticMap.polar Q x v / Q v) • v
  map_add' x y := by
    simp only [QuadraticMap.polar_add_left, add_div, add_smul]
    abel
  map_smul' a x := by
    simp only [QuadraticMap.polar_smul_left, smul_eq_mul, mul_div_assoc,
      smul_add, smul_smul, RingHom.id_apply]

omit [CharP K 2] in
@[simp] theorem symmetryLinear_apply (x : V) :
    symmetryLinear Q v x = x + (QuadraticMap.polar Q x v / Q v) • v := rfl

/-- The polar value on every diagonal is zero in characteristic two. -/
theorem symmetry_polar_self : QuadraticMap.polar Q v v = 0 := by
  rw [QuadraticMap.polar_self, nsmul_eq_mul]
  change (2 : K) * Q v = 0
  have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [ht, zero_mul]

/-- Both inverse actions are the same symmetry, including radical directions. -/
theorem symmetryLinear_involutive : Function.Involutive (symmetryLinear Q v) := by
  intro x
  simp only [symmetryLinear_apply, QuadraticMap.polar_add_left,
    QuadraticMap.polar_smul_left, symmetry_polar_self, smul_zero, add_zero]
  rw [add_assoc, ← add_smul]
  have hc : QuadraticMap.polar Q x v / Q v + QuadraticMap.polar Q x v / Q v = 0 := by
    rw [← two_mul]
    have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    rw [ht, zero_mul]
  rw [hc, zero_smul, add_zero]

/-- Complete quadratic preservation for every nonzero-norm direction. -/
theorem symmetryLinear_quadratic (hv : Q v ≠ 0) (x : V) :
    Q (symmetryLinear Q v x) = Q x := by
  have he : Q (x + (QuadraticMap.polar Q x v / Q v) • v) =
      Q x + (QuadraticMap.polar Q x v / Q v)^2 * Q v +
        (QuadraticMap.polar Q x v / Q v) * QuadraticMap.polar Q x v := by
    have h := (Q.polar_smul_right (QuadraticMap.polar Q x v / Q v) x v)
    rw [QuadraticMap.polar, Q.map_smul, smul_eq_mul] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  rw [symmetryLinear_apply, he]
  have hcoef : (QuadraticMap.polar Q x v / Q v)^2 * Q v =
      (QuadraticMap.polar Q x v / Q v) * QuadraticMap.polar Q x v := by
    field_simp [hv]
  rw [hcoef, add_assoc, ← two_mul]
  have ht : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [ht, zero_mul, add_zero]

/-- Independent quadratic symmetry isometry, with both inverse actions. -/
def symmetryIsometry (hv : Q v ≠ 0) : Q.IsometryEquiv Q where
  toLinearEquiv :=
    { toLinearMap := symmetryLinear Q v
      invFun := symmetryLinear Q v
      left_inv := symmetryLinear_involutive Q v
      right_inv := symmetryLinear_involutive Q v }
  map_app' := symmetryLinear_quadratic Q v hv

@[simp] theorem symmetryIsometry_apply (hv : Q v ≠ 0) (x : V) :
    symmetryIsometry Q v hv x = x + (QuadraticMap.polar Q x v / Q v) • v := rfl
end LocalDensityMass.Quadratic

namespace LocalDensityMass.QuadraticOrthogonal
universe u
variable {A M K : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  [Module.Free A M] [Field K] [Algebra A K] [CharP K 2]
  {r : ℕ} (b : Basis (Fin r) A M) (Q : QuadraticForm A M)

/-- Independent eq5a direction gives a full quadratic point with both matrices. -/
def symmetryPoint (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) : pointGroup b Q K :=
  isometryPoint b Q (Quadratic.symmetryIsometry (ScalarExtension.quadratic (T := K) Q) v hv)

/-- Every tensor vector recovers the eq5a formula, independently of a lift. -/
theorem symmetryPoint_action (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) (x : K ⊗[A] M) :
    NaiveOrthogonal.linearEquiv 0 (b.baseChange K) (symmetryPoint b Q v hv).val x =
      x + (QuadraticMap.polar (ScalarExtension.quadratic (T := K) Q) x v /
        ScalarExtension.quadratic (T := K) Q v) • v := by
  rw [symmetryPoint, isometryPoint_linear]
  rfl

/-- Independent eq5a symmetry has literal reduced-target field coordinates. -/
def reducedSymmetryCoordinates (v : K ⊗[A] M)
    (hv : ScalarExtension.quadratic (T := K) Q v ≠ 0) :
    (Ring b Q ⧸ nilradical (Ring b Q)) →ₐ[A] K :=
  ReducedCoordinates.factor ((represented b Q).symm (symmetryPoint b Q v hv))
end LocalDensityMass.QuadraticOrthogonal
