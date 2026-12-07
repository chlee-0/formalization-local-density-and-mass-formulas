import LocalDensityMass.MassFormula.LatticeDensity
import LocalDensityMass.MassFormula.DensityBasisChange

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

/-- The density is independent of the basis of the completed lattice and
agrees with the finite-place density of its Gram in any basis. -/
theorem latticeLocalDensity_eq_of_basisGram
    (L₀ : BasedLattice (𝓞 F) F n) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : GL (Fin n) Fv) (hP : loc v M.1 = locAct v P (std v))
    (L : BasedLattice 𝔬 Fv n)
    (hGram : L.gram.map ιv = P.valᵀ * ((L₀.gram.map (NF.ι v)).map ιv) * P.val) :
    latticeLocalDensity v L₀ M hInt =
      LocalDensity.finitePlaceDensity L (NF.π v) (NF.irreducible_π v) := by
  unfold latticeLocalDensity
  exact completed_gram_density_eq v _ P
    (completedBasisMatrix v M (completedLatticeBasis v M))
    (hP.symm.trans (loc_eq_completedBasisMatrix v M (completedLatticeBasis v M)))
    L _ hGram (completedBasisGram_map v L₀ M hInt _ _)

/-- In particular the defining value is obtained from every integral
basis of the completed submodule. -/
theorem latticeLocalDensity_eq_basis
    (L₀ : BasedLattice (𝓞 F) F n) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (b : Module.Basis (Fin n) 𝔬 (loc v M.1)) :
    latticeLocalDensity v L₀ M hInt = LocalDensity.finitePlaceDensity
      (completedBasisGram v L₀ M hInt (completedBasisMatrix v M b)
        (loc_eq_completedBasisMatrix v M b)) (NF.π v) (NF.irreducible_π v) :=
  latticeLocalDensity_eq_of_basisGram v L₀ M hInt
    (completedBasisMatrix v M b) (loc_eq_completedBasisMatrix v M b)
    (completedBasisGram v L₀ M hInt (completedBasisMatrix v M b)
      (loc_eq_completedBasisMatrix v M b))
    (completedBasisGram_map v L₀ M hInt (completedBasisMatrix v M b)
      (loc_eq_completedBasisMatrix v M b))

end LocalDensityMass.MassFormula
