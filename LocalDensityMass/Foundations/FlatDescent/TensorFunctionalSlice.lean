import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGeometricPointDetection

/-! Finite coordinate subcomodules from the entire coalgebra law. Slices use
ALL linear functionals, not only field-valued algebra points. -/
noncomputable section
open scoped TensorProduct
universe u
namespace LocalDensityMass.FiniteCoordinateSubcomodule
variable {k : Type u} [Field k]
variable {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Right-factor contraction by an arbitrary linear functional. -/
def slice (φ : N →ₗ[k] k) : M ⊗[k] N →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap.comp (TensorProduct.map LinearMap.id φ)

@[simp] theorem slice_tmul (φ : N →ₗ[k] k) (x : M) (y : N) :
    slice φ (x ⊗ₜ[k] y) = φ y • x := by simp [slice]

end LocalDensityMass.FiniteCoordinateSubcomodule
