import LocalDensityMass.Foundations.OrthogonalGroups.RadicalTransvectionLift
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PolarKernelScalarExtensionBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Same odd residual space has its whole receiving polar kernel
equal to the normalized radical line, for every receiving extension field. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)
/-- Every normalized receiving radical vector spans the entire
geometric kernel, derived from parity and scalar coefficients. -/
theorem residualPolarKernel_eq_line (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∀ (r : K ⊗[κ] L.Residual D i)
      (_hQr : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) r = 1)
      (_hr : ∀ x, QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) r x = 0),
      LinearMap.ker (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin =
        Quadratic.radicalLine (K := K) r := by
  classical
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  letI := Module.Finite.of_basis ((L.residualQuadraticBasis D i).baseChange K)
  change Odd (Module.finrank κ (L.Residual D i)) at ho
  obtain ⟨r₀, hQ₀, hr₀⟩ :=
    (Quadratic.odd_finrank_iff_polar_witness (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i)).mp ho
  have hker := Quadratic.polar_kernel_eq_span (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) r₀ hQ₀ hr₀
  let b := Module.Free.chooseBasis κ K
  have hbound := ScalarExtension.polar_kernel_le_scalar_span b
    (L.residualQuadratic D i) (K := K) r₀ (le_of_eq hker)
  intro r hQr hr
  have hrne : r ≠ 0 := by
    intro h
    have : (0 : K) = 1 := by simpa only [h, QuadraticMap.map_zero] using hQr
    exact zero_ne_one this
  have hle : Quadratic.radicalLine (K := K) r ≤
      LinearMap.ker (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin := by
    change Submodule.span K {r} ≤ _
    rw [Submodule.span_singleton_le_iff_mem]
    exact LinearMap.mem_ker.mpr (LinearMap.ext hr)
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  change _ ≤ Module.finrank K (Submodule.span K {r})
  rw [finrank_span_singleton hrne]
  have hd := Submodule.finrank_mono hbound
  have hr₀ne : (1 : K) ⊗ₜ[κ] r₀ ≠ 0 := by
    intro hz
    have hq : ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) ((1 : K) ⊗ₜ[κ] r₀) = 0 :=
      hz ▸ QuadraticMap.map_zero _
    rw [ScalarExtension.quadratic_tmul, mul_one, mul_one] at hq
    exact hQ₀ ((algebraMap κ K).injective (by simpa only [map_zero] using hq))
  rwa [finrank_span_singleton hr₀ne] at hd
end LocalDensityMass.BasedLattice
