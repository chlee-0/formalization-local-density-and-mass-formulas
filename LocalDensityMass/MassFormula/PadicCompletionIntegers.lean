import LocalDensityMass.MassFormula.PadicCompletion
import LocalDensityMass.MassFormula.CompletionIntegers

noncomputable section

open IsDedekindDomain NumberField
open QuadFormsKB.Analysis (resChar)

namespace LocalDensityMass.MassFormula

variable {F : Type} [Field F] [NumberField F]

/-- The spectral unit ball for the completion algebra is the adic ring of integers. -/
theorem spectralNorm_le_one_iff_mem_completionIntegers
    {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p)
    (x : v.adicCompletion F) :
    letI := completionPadicAlgebra v hv
    spectralNorm ℚ_[p] (v.adicCompletion F) x ≤ 1 ↔ x ∈ v.adicCompletionIntegers F := by
  letI := completionPadicAlgebra v hv
  letI := completion_finiteDimensional v hv
  exact FiniteExtension.spectralNorm_le_one_iff_mem_adicCompletionIntegers p F v
    (continuous_completion_algebraMap v hv) x

local instance completionIntegersPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The dyadic spectral and adic rings of integers agree as subrings of the completion. -/
theorem integers_eq_completionIntegers (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = 2) :
    letI := completionPadicAlgebra v hv
    letI := completion_finiteDimensional v hv
    FiniteExtension.Integers (v.adicCompletion F) = (v.adicCompletionIntegers F).toSubring := by
  letI := completionPadicAlgebra v hv
  letI := completion_finiteDimensional v hv
  exact FiniteExtension.integers_eq_adicCompletionIntegers F v
    (continuous_completion_algebraMap v hv)

end LocalDensityMass.MassFormula
