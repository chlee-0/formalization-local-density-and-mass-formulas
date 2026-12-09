import LocalDensityMass.Geometry.Kernel.SchemeKernel.PolarKernelScalarExtensionBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteSupport
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-! Basic results on nondegeneracy of the even polar form. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.Quadratic
variable {k V : Type*} [Field k] [Finite k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] (Q : QuadraticForm k V)

/-- Even parity and quadratic radical zero force the entire polar kernel zero. -/
theorem polar_kernel_eq_bot_of_even (hQ : radical Q = ⊥)
    (he : Even (Module.finrank k V)) : LinearMap.ker Q.polarBilin = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  by_contra hzero
  have hx0 : x ≠ 0 := hzero
  have hqx : Q x ≠ 0 := by
    intro h
    have hz := (polarRadical_zero_iff Q hQ ⟨x,hx⟩).mp h
    exact hx0 (congrArg Subtype.val hz)
  have ho := (odd_finrank_iff_polar_witness Q hQ).mpr
    ⟨x,hqx,fun y => LinearMap.congr_fun hx y⟩
  rcases he with ⟨a,ha⟩
  rcases ho with ⟨b,hb⟩
  omega
end LocalDensityMass.Quadratic

namespace LocalDensityMass.ScalarExtension
variable {k K V : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module.Free k V] (Q : QuadraticForm k V)

/-- Entire receiving kernel vanishes by contraction of every coefficient.
No finite, algebraic or closed receiving-field hypothesis is used. -/
theorem polar_kernel_eq_bot (hQ : LinearMap.ker Q.polarBilin = ⊥) :
    LinearMap.ker (quadratic (T := K) Q).polarBilin = ⊥ := by
  classical
  let b := Module.Free.chooseBasis k K
  have h := polar_kernel_le_scalar_span b Q (K := K) 0 (by simpa using le_of_eq hQ)
  have hz : (1 : K) ⊗ₜ[k] (0 : V) = 0 := by simp
  have hbot : LinearMap.ker (quadratic (T := K) Q).polarBilin ≤ ⊥ := by simpa [hz] using h
  exact le_antisymm hbot bot_le

/-- Scalar polar nondegeneracy, including zero spaces. -/
theorem polar_nondegenerate (hQ : LinearMap.ker Q.polarBilin = ⊥) :
    (quadratic (T := K) Q).polarBilin.Nondegenerate := by
  have hr : LinearMap.BilinForm.IsRefl (quadratic (T := K) Q).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (quadratic (T := K) Q) y x).trans h
  apply hr.nondegenerate_iff_separatingLeft.mpr
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  exact polar_kernel_eq_bot Q hQ
end LocalDensityMass.ScalarExtension

namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same even residual factor has genuinely nondegenerate receiving
polar form over every extension field, with zero factor retained. -/
theorem residualEvenPolar_nondegenerate (i : ℕ)
    (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.Nondegenerate := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  change Even (Module.finrank κ (L.Residual D i)) at he
  apply ScalarExtension.polar_nondegenerate
  exact Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) he

end LocalDensityMass.BasedLattice
