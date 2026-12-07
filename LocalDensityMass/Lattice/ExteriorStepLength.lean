import LocalDensityMass.Lattice.ExteriorFiltrationInjective
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Length

noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

/-- Finite length of the same exterior-filtration step.
No caller injectivity,quotient cardinality,rank or basis certificate. -/
theorem exteriorStepQuotient_length (i : ℕ) :
    letI := L.normStepModule D i
    Module.length A (L.ExteriorStepQuotient D i) =
      ((Module.finrank κ (L.NormStepQuotient D i)).choose 2 : ℕ∞) := by
  letI := L.normStepModule D i
  letI := L.exteriorStepModule D i
  letI : Module.Finite κ (L.NormStepQuotient D i) :=
    ResidueScalars.finiteModule D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
        (L.normLatticeStep D i) (L.pi_smul_mem_normLatticeStep D i))
  let e := L.exteriorStepEquiv D i
  letI : Module.Finite κ (L.ExteriorStepQuotient D i) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  letI := D.reduction.toAlgebra
  letI : IsScalarTower A κ (L.ExteriorStepQuotient D i) :=
    ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective
      (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
        (L.exteriorFiltrationStep D i) (L.pi_smul_mem_exteriorFiltration D i))
  rw [Module.length_eq_of_surjective (R:=κ) (S:=A) (M:=L.ExteriorStepQuotient D i)
    D.reduction_surjective,Module.length_eq_finrank,← e.finrank_eq,exteriorPower.finrank_eq]
end LocalDensityMass.BasedLattice
