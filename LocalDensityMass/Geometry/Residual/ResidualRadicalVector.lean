import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import LocalDensityMass.Invariants.QuadraticParity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopkinsLevitzki

/-! Odd residual spaces supply a normalized geometric polar
radical vector. No caller-selected line or inverse-two normalization. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.ScalarExtension
variable {k K V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module.Free k V]
/-- A whole radical vector remains polar-radical on every receiving tensor. -/
theorem polar_tmul_zero (Q : QuadraticForm k V) (r : V)
    (hr : ∀ x, QuadraticMap.polar Q r x = 0) (z : K ⊗[k] V) :
    QuadraticMap.polar (quadratic (T := K) Q) (1 ⊗ₜ[k] r) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact QuadraticMap.polar_zero_right _ _
  | add x y hx hy => rw [QuadraticMap.polar_add_right, hx, hy, add_zero]
  | tmul a x =>
    change (quadratic (T := K) Q).polarBilin (1 ⊗ₜ[k] r) (a ⊗ₜ[k] x) = 0
    rw [quadratic_polar, LinearMap.BilinForm.baseChange_tmul]
    simp only [QuadraticMap.polarBilin_apply_apply, hr x, zero_smul]
end LocalDensityMass.ScalarExtension
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] [IsAlgClosed K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
/-- Odd residual parity constructs a receiving vector of Q=1 in
the polar radical. No geometric radical or line certificate is supplied. -/
theorem exists_normalizedResidualPolarVector (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ r : K ⊗[κ] L.Residual D i,
      ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1 ∧
        ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0 := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  change Odd (Module.finrank κ (L.Residual D i)) at ho
  obtain ⟨r, hQr, hr⟩ :=
    (Quadratic.odd_finrank_iff_polar_witness (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i)).mp ho
  let q := algebraMap κ K (L.residualQuadratic D i r)
  have hq : q ≠ 0 := fun h => hQr ((algebraMap κ K).injective (by simpa only [map_zero] using h))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (by decide : 0 < 2)
  refine ⟨a • (1 ⊗ₜ[κ] r), ?_, ?_⟩
  · rw [QuadraticMap.map_smul, ScalarExtension.quadratic_tmul]
    change (a * a) * (q * 1 * 1) = 1
    rw [← pow_two, ha, mul_one, mul_one, inv_mul_cancel₀ hq]
  · intro x
    rw [QuadraticMap.polar_smul_left, ScalarExtension.polar_tmul_zero _ r hr x, smul_zero]
end LocalDensityMass.BasedLattice
