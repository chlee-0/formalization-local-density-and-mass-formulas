import LocalDensityMass.Geometry.Residual.EvenResidualNormalUnipotence
import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryBasic

/-! Quadratic symmetries at unit norms over arbitrary characteristic-
two algebras. Both inverse actions and the whole quadratic polynomial are
retained before any field specialization. -/
noncomputable section
open Module
open scoped TensorProduct


namespace LocalDensityMass.Quadratic
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
/-- Both inverse actions of the base-field symmetry are the same formula, giving its group inverse equation. -/
theorem quadraticSymmetry_inv (Q : QuadraticForm K V) (v : V) (hv : Q v ≠ 0) :
    (quadraticSymmetry Q v hv)⁻¹ = quadraticSymmetry Q v hv := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rfl
end LocalDensityMass.Quadratic
