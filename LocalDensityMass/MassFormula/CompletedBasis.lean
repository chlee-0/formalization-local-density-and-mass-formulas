import QuadFormsKB.Lattices.ClassSet
import Mathlib.Algebra.Module.Lattice
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- A completed lattice is free of rank equal to the ambient dimension,
since its coefficient ring is a discrete valuation ring. -/
def completedLatticeBasis (M : Lat F n) :
    Module.Basis (Fin n) 𝔬 (loc v M.1) := by
  letI : (loc v M.1).IsFullLattice Fv := loc_isLattice v M.2
  haveI := Submodule.IsLattice.finite Fv (loc v M.1)
  haveI := Submodule.IsLattice.free Fv (loc v M.1)
  exact Module.finBasisOfFinrankEq 𝔬 (loc v M.1)
    (by simpa only [Fintype.card_fin] using
      Submodule.IsLattice.finrank_of_pi Fv (loc v M.1))

end LocalDensityMass.MassFormula
