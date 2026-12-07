import LocalDensityMass.Geometry.Kernel.Unipotence.NilpotentSplitKernel
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Whole arbitrary-index coefficient quotients, including nilpotent ideals. -/
noncomputable section
open scoped Pointwise
namespace LocalDensityMass.FinsuppIdealResidue
variable {R ι : Type*} [CommRing R]

def coefficients (I : Ideal R) : (ι →₀ R) →ₗ[R] (ι →₀ R ⧸ I) :=
  Finsupp.mapRange.linearMap (Algebra.ofId R (R ⧸ I)).toLinearMap

theorem coefficients_apply (I : Ideal R) (v : ι →₀ R) (i : ι) :
    coefficients I v i = Ideal.Quotient.mk I (v i) := rfl

theorem coefficients_surjective (I : Ideal R) : Function.Surjective (coefficients (ι := ι) I) :=
  Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective

theorem coefficients_ker (I : Ideal R) :
    LinearMap.ker (coefficients (ι := ι) I) = I • (⊤ : Submodule R (ι →₀ R)) := by
  classical
  apply le_antisymm
  · intro v hv
    have hc (i : ι) : v i ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact congrArg (fun w : ι →₀ R ⧸ I => w i) (LinearMap.mem_ker.mp hv)
    rw [← v.sum_single]
    apply Submodule.sum_mem
    intro i _
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem_smul (hc i) Submodule.mem_top
  · apply Submodule.smul_le.mpr
    intro a ha v _
    change coefficients I (a • v) = 0
    ext i
    change Ideal.Quotient.mk I (a * v i) = 0
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]

/-- The entire coefficient quotient has the coordinatewise reduction. -/
def equiv (I : Ideal R) :
    ((ι →₀ R) ⧸ I • (⊤ : Submodule R (ι →₀ R))) ≃ₗ[R] (ι →₀ R ⧸ I) :=
  Submodule.quotEquivOfEq _ _ (coefficients_ker (ι := ι) I).symm ≪≫ₗ
    (coefficients I).quotKerEquivOfSurjective (coefficients_surjective I)

theorem equiv_mk (I : Ideal R) (v : ι →₀ R) :
    equiv I (Submodule.Quotient.mk v) = coefficients I v := by
  exact (coefficients I).quotKerEquivOfSurjective_apply_mk (coefficients_surjective I) v

end LocalDensityMass.FinsuppIdealResidue

namespace LocalDensityMass.NilpotentSplitKernel
variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]
theorem reduction_mk (I : Ideal R) (f : M →ₗ[R] P) (x : M) :
    reduction I f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl
end LocalDensityMass.NilpotentSplitKernel
