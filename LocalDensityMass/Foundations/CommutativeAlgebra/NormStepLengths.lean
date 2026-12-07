import LocalDensityMass.Lattice.ExteriorFiltration
import LocalDensityMass.Foundations.LocalFields.DVRRelationLength
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen

/-! Finite lengths needed for the norm-step dimension formula.
The full-rank basis and scalar descent are constructed internally. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Every pi-reduced B_i has length n, with its internally chosen basis. -/
theorem normLattice_uniformizerQuotient_length (i : ℕ) :
    Module.length A ((L.normLattice D.uniformizer i) ⧸
      LinearMap.range (D.uniformizer • (LinearMap.id :
        (L.normLattice D.uniformizer i) →ₗ[A] (L.normLattice D.uniformizer i)))) = n := by
  have h := PiRelationModule.reduction_length D.uniformizer D.uniformizer_irreducible
    (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
  simpa only [Fintype.card_fin] using h

/-- A-length of the norm-step quotient is its descended kappa dimension. -/
theorem normStepQuotient_length_eq_finrank (i : ℕ) :
    letI := L.normStepModule D i
    Module.length A (L.NormStepQuotient D i) = (Module.finrank κ (L.NormStepQuotient D i):ℕ∞) := by
  letI := L.normStepModule D i
  letI := D.reduction.toAlgebra
  letI : Module.Finite κ (L.NormStepQuotient D i) :=
    ResidueScalars.finiteModule D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))
  letI : IsScalarTower A κ (L.NormStepQuotient D i) :=
    ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
        (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))
  rw [Module.length_eq_of_surjective (R:=κ) (S:=A) (M:=L.NormStepQuotient D i)
    D.reduction_surjective,Module.length_eq_finrank]
end LocalDensityMass.BasedLattice
