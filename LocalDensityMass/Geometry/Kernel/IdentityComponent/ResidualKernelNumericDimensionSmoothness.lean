import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelReductionSmoothness
import LocalDensityMass.Geometry.Residual.ResidualProductDimension
import LocalDensityMass.Geometry.Smoothening.SmoothCotangentRank

/-! Numerical dimensions for the same source, target, whole kernel and U.
Whole-kernel addition was before the canonical reduction comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]

/-- Whole-kernel dimension is a finite natural and supports the numerical subtraction. -/
theorem residualKernel_numeric_dimension_data_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    ∃ t : ℕ, topologicalKrullDim (L.residualKernelObject D m hm).left =
      (t : WithBot ENat) ∧
      (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ≤ (n * (n - 1) / 2) ∧
      t = (n * (n - 1) / 2) - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
  obtain ⟨g, h, t, hg, hh, ht, hgt, hbound, hsub⟩ :=
    L.residualKernel_nat_dimensions_of_smoothness D m hm K Smoothness
  have hg' : g = (n * (n - 1) / 2) := by
    rw [L.componentResidueObject_dimension D m hm] at hg
    exact_mod_cast hg.symm
  have hh' : h = (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) := by
    rw [L.residualProductTarget_dimension D] at hh
    exact_mod_cast hh.symm
  rw [hg', hh'] at hbound hsub
  exact ⟨t, ht, hbound, hsub⟩

/-- Numerical dimension of the same whole kernel, including empty support and ranks0/1. -/
theorem residualKernel_dimension_formula_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    topologicalKrullDim (L.residualKernelObject D m hm).left =
      (((n * (n - 1) / 2) - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) : ℕ) : WithBot ENat) := by
  obtain ⟨t, ht, _, hsub⟩ := L.residualKernel_numeric_dimension_data_of_smoothness D m hm K Smoothness
  rw [ht, hsub]

/-- Same numerical dimension of U via the canonical whole-kernel Iso. -/
theorem residualReducedKernel_dimension_formula_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    topologicalKrullDim (L.residualReducedKernelObject D m hm).left =
      (((n * (n - 1) / 2) - (∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) : ℕ) : WithBot ENat) := by
  have h : topologicalKrullDim (L.residualReducedKernelObject D m hm).left =
      topologicalKrullDim (L.residualKernelObject D m hm).left :=
    (L.residualKernelReductionIsoOfSmoothness D m hm K Smoothness).inv.left.homeomorph.isHomeomorph.topologicalKrullDim_eq _
  exact h.trans (L.residualKernel_dimension_formula_of_smoothness D m hm K Smoothness)

end LocalDensityMass.BasedLattice
