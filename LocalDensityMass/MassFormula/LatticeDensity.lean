import LocalDensityMass.MassFormula.CompletedBasisGram
import LocalDensityMass.MassFormula.LocalBasis
import LocalDensityMass.LocalDensity.Dyadic.FinitePlaceDensityValue

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.LocalDensity
open QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- The half-normalized density of the completed lattice for the integral
bilinear pairing (Gan–Yu, Definition 3.5). The choice of basis is immaterial. -/
def latticeLocalDensity
    (L₀ : BasedLattice (𝓞 F) F n) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) : ℝ :=
  LocalDensity.finitePlaceDensity
    (completedBasisGram v L₀ M hInt
      (completedBasisMatrix v M (completedLatticeBasis v M))
      (loc_eq_completedBasisMatrix v M (completedLatticeBasis v M)))
    (NF.π v) (NF.irreducible_π v)

end LocalDensityMass.MassFormula
