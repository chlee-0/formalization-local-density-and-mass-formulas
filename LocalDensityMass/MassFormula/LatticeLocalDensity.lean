import LocalDensityMass.LocalDensity.ExplicitFactor
import LocalDensityMass.MassFormula.LatticeDensityInvariance

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass

open QuadFormsKB.Lattices (Lat loc)
open QuadFormsKB.LocalDensity

/-- An integral symmetric bilinear lattice in a nondegenerate quadratic
space over a number field, presented by an ambient Gram and a full
lattice. The quadratic form is the diagonal of the bilinear pairing. -/
structure QuadraticLattice (F : Type) [Field F] [NumberField F] (n : ℕ) where
  ambient : BasedLattice (𝓞 F) F n
  lattice : Lat F n
  isIntegral : ∀ x ∈ lattice.1, ∀ y ∈ lattice.1,
    (ambient.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)

namespace QuadraticLattice

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (M : QuadraticLattice F n) (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- A Gram presentation of the completed integral bilinear lattice in
a chosen basis of its completion. -/
def completionGram : BasedLattice 𝔬 Fv n :=
  MassFormula.completedBasisGram v M.ambient M.lattice M.isIntegral
    (MassFormula.completedBasisMatrix v M.lattice
      (MassFormula.completedLatticeBasis v M.lattice))
    (MassFormula.loc_eq_completedBasisMatrix v M.lattice
      (MassFormula.completedLatticeBasis v M.lattice))

/-- The half-normalized local density of an integral bilinear lattice at a
finite place, as in Gan–Yu, Definition 3.5. No local basis is an input. -/
def localDensity : ℝ :=
  MassFormula.latticeLocalDensity v M.ambient M.lattice M.isIntegral

/-- The local density is the explicit factor of the completed lattice
in any basis (Gan–Yu, Theorem 7.3, and Theorem 8.1). -/
theorem localDensity_eq_explicitFactor_of_basis (b : Module.Basis (Fin n) 𝔬 (loc v M.lattice.1)) :
    M.localDensity v = LocalDensity.explicitFactor
      (MassFormula.completedBasisGram v M.ambient M.lattice M.isIntegral
        (MassFormula.completedBasisMatrix v M.lattice b)
        (MassFormula.loc_eq_completedBasisMatrix v M.lattice b))
      (NF.π v) (NF.irreducible_π v) :=
  (MassFormula.latticeLocalDensity_eq_basis v M.ambient M.lattice M.isIntegral b).trans
    (LocalDensity.finitePlaceDensity_eq_explicitFactor _ (NF.π v) (NF.irreducible_π v))

/-- The explicit factor of a chosen Gram presentation of the completed
lattice equals its basis-independent local density. -/
theorem localDensity_eq_explicitFactor :
    M.localDensity v = LocalDensity.explicitFactor (M.completionGram v)
      (NF.π v) (NF.irreducible_π v) :=
  M.localDensity_eq_explicitFactor_of_basis v (MassFormula.completedLatticeBasis v M.lattice)

end QuadraticLattice
end LocalDensityMass
