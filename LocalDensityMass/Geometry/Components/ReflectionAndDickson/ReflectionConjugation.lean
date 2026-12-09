import LocalDensityMass.Foundations.OrthogonalGroups.PointIsometryBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflectionPointBasic
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Conjugation of the integral h reflection, with its whole
normalized norm and both point matrices retained. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix Module
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

include hπ in
/-- The same normalized integral unit is preserved by an isometry. -/
theorem reflectionNorm_unit (e : L.IntegralIsometry L) (v : L.normLattice π i)
    (hv : IsUnit (L.integralQValue π i v)) :
    IsUnit (L.integralQValue π i (e.normEquiv π i v)) := by
  rw [e.integralQValue π hπ i v]
  exact hv

/-- Entire integral reflection coefficients commute with the isometry. -/
theorem reflectionCoefficient_isometry (e : L.IntegralIsometry L)
    (v : L.normLattice π i) (hv : IsUnit (L.integralQValue π i v)) (x : Fin n → A) :
    L.reflectionCoefficient π i hπ (e.normEquiv π i v)
      (L.reflectionNorm_unit π i hπ e v hv) (e x) =
      L.reflectionCoefficient π i hπ v hv x := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hπ) hv.ne_zero)
  have he := L.reflectionCoefficient_spec π i hπ (e.normEquiv π i v)
    (L.reflectionNorm_unit π i hπ e v hv) (e x)
  rw [e.integralQValue π hπ i v] at he
  rw [he, L.reflectionCoefficient_spec]
  exact e.pairing v x

/-- Whole integral linear reflection conjugacy, before passing to components. -/
theorem reflectionLinear_isometry (e : L.IntegralIsometry L)
    (v : L.normLattice π i) (hv : IsUnit (L.integralQValue π i v)) (x : Fin n → A) :
    e (L.reflectionLinear π i hπ v hv x) =
      L.reflectionLinear π i hπ (e.normEquiv π i v)
        (L.reflectionNorm_unit π i hπ e v hv) (e x) := by
  simp only [reflectionLinear_apply, map_sub, map_smul,
    L.reflectionCoefficient_isometry π i hπ e v hv x]
  rfl

/-- Point conjugation, including the inverse matrix by point faithfulness. -/
theorem integralReflectionNaivePoint_conjugate (g : NaiveOrthogonal.Point L.gram A)
    (v : L.normLattice π i) (hv : IsUnit (L.integralQValue π i v)) :
    g * L.integralReflectionNaivePoint π i hπ v hv * g⁻¹ =
      L.integralReflectionNaivePoint π i hπ ((L.originalPointIsometry g).normEquiv π i v)
        (L.reflectionNorm_unit π i hπ (L.originalPointIsometry g) v hv) := by
  have hc : g * L.integralReflectionNaivePoint π i hπ v hv =
      L.integralReflectionNaivePoint π i hπ ((L.originalPointIsometry g).normEquiv π i v)
        (L.reflectionNorm_unit π i hπ (L.originalPointIsometry g) v hv) * g := by
    apply NaiveOrthogonal.Point.matrix_injective L.gram
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (g.matrix * (L.integralReflectionNaivePoint π i hπ v hv).matrix) *ᵥ x =
      ((L.integralReflectionNaivePoint π i hπ ((L.originalPointIsometry g).normEquiv π i v)
        (L.reflectionNorm_unit π i hπ (L.originalPointIsometry g) v hv)).matrix * g.matrix) *ᵥ x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      L.integralReflectionNaivePoint_apply, L.integralReflectionNaivePoint_apply]
    simpa only [← L.originalPointIsometry_apply] using
      L.reflectionLinear_isometry π i hπ (L.originalPointIsometry g) v hv x
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

/-- Every receiving scalar algebra retains the entire conjugation equation,
including zero and nonflat algebras and both inverse-matrix values. -/
theorem integralReflectionNaivePoint_conjugate_scalar {T : Type*} [CommRing T] [Algebra A T]
    (φ : A →ₐ[A] T) (g : NaiveOrthogonal.Point L.gram A)
    (v : L.normLattice π i) (hv : IsUnit (L.integralQValue π i v)) :
    NaiveOrthogonal.Point.mapHom L.gram φ g *
      NaiveOrthogonal.Point.mapHom L.gram φ (L.integralReflectionNaivePoint π i hπ v hv) *
        (NaiveOrthogonal.Point.mapHom L.gram φ g)⁻¹ =
      NaiveOrthogonal.Point.mapHom L.gram φ
        (L.integralReflectionNaivePoint π i hπ ((L.originalPointIsometry g).normEquiv π i v)
          (L.reflectionNorm_unit π i hπ (L.originalPointIsometry g) v hv)) := by
  simpa only [map_mul, map_inv] using congrArg (NaiveOrthogonal.Point.mapHom L.gram φ)
    (L.integralReflectionNaivePoint_conjugate π i hπ g v hv)
end LocalDensityMass.BasedLattice
