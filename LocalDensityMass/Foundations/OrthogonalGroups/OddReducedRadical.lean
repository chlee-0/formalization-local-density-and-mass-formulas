import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizer
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReductionTopology
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PolarKernelScalarExtensionBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Same odd residual space: radical witness and reduced-test action.
No algebraic closure, normalized receiving vector or scheme equivalence is supplied. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Odd parity supplies an unnormalized base-field radical vector. -/
theorem exists_oddResidualPolarVector (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ r₀ : L.Residual D i, L.residualQuadratic D i r₀ ≠ 0 ∧
      LinearMap.ker (L.residualQuadratic D i).polarBilin = Submodule.span κ {r₀} := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  obtain ⟨r₀,hQr,hr⟩ := (Quadratic.odd_finrank_iff_polar_witness
    (L.residualQuadratic D i) (L.residual_quadratic_radical_eq_bot D i)).mp ho
  exact ⟨r₀,hQr,Quadratic.polar_kernel_eq_span (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) r₀ hQr hr⟩

/-- Same vector is fixed by both actions on every reduced algebra. -/
theorem exists_oddResidual_allReducedPoint_fix_radical (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ r₀ : L.Residual D i, L.residualQuadratic D i r₀ ≠ 0 ∧
      ∀ (T : Type u) [CommRing T] [Algebra κ T] [IsReduced T]
        (g : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T),
      NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T) g.val
        (1 ⊗ₜ[κ] r₀) = 1 ⊗ₜ[κ] r₀ ∧
      (NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T) g.val).symm
        (1 ⊗ₜ[κ] r₀) = 1 ⊗ₜ[κ] r₀ := by
  letI := L.residualModule D i
  obtain ⟨r₀,hQr,hker⟩ := L.exists_oddResidualPolarVector D i ho
  exact ⟨r₀,hQr,fun T _ _ _ g => QuadraticOrthogonal.point_fix_radical_of_reduced
    (L.residualQuadratic D i) r₀ hQr hker (L.residualQuadraticBasis D i) g⟩

/-- Same reduced H_i coordinate quotient, not merely geometric points. -/
theorem exists_oddResidual_reducedUniversal_fix_radical (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ r₀ : L.Residual D i, L.residualQuadratic D i r₀ ≠ 0 ∧
      NaiveOrthogonal.linearEquiv 0
        ((L.residualQuadraticBasis D i).baseChange (L.residualReducedQuadraticRing D i))
        (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (L.residualReducedQuadraticQuotient D i)).val (1 ⊗ₜ[κ] r₀) = 1 ⊗ₜ[κ] r₀ := by
  letI := L.residualModule D i
  obtain ⟨r₀,hQr,hker⟩ := L.exists_oddResidualPolarVector D i ho
  exact ⟨r₀,hQr,QuadraticOrthogonal.reducedUniversalPoint_fix_radical
    (L.residualQuadratic D i) r₀ hQr hker (L.residualQuadraticBasis D i)⟩
/-- The same reduced H_i dimension is the dimension of an explicit
fixed-vector coordinate quotient. No numerical or smoothness premise is received. -/
theorem exists_oddResidual_fixedRadical_dimension (i : ℕ)
    (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ∃ r₀ : L.Residual D i, L.residualQuadratic D i r₀ ≠ 0 ∧
      ringKrullDim (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) r₀) = ringKrullDim (L.residualReducedQuadraticRing D i) := by
  letI := L.residualModule D i
  obtain ⟨r₀,hQr,hker⟩ := L.exists_oddResidualPolarVector D i ho
  exact ⟨r₀,hQr,(QuadraticOrthogonal.fixedRadicalRing_krullDim_eq
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) r₀ hQr hker).trans
      (AffineReductionTopology.nilradicalQuotient_krullDim (L.residualQuadraticRing D i)).symm⟩
end LocalDensityMass.BasedLattice
