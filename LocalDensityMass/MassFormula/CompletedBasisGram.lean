import LocalDensityMass.MassFormula.LocalizedGram
import QuadFormsKB.Lattices.ClassSet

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

/-- The pairing on a globally integral lattice, expressed in an arbitrary
basis matrix of its completed lattice. -/
def completedBasisGram
    (L₀ : BasedLattice (𝓞 F) F n) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : GL (Fin n) Fv) (hP : loc v M.1 = locAct v P (std v)) :
    BasedLattice 𝔬 Fv n :=
  (exists_localized_basedLattice v L₀ M.1
    (fun x hx y hy => Submodule.mem_one.mp (hInt x hx y hy)) P hP).choose

/-- The Gram on the same ambient pairing and basis, before restriction
to integral coefficients. -/
theorem completedBasisGram_map
    (L₀ : BasedLattice (𝓞 F) F n) (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : GL (Fin n) Fv) (hP : loc v M.1 = locAct v P (std v)) :
    (completedBasisGram v L₀ M hInt P hP).gram.map ιv =
      P.valᵀ * ((L₀.gram.map (NF.ι v)).map ιv) * P.val :=
  (exists_localized_basedLattice v L₀ M.1
    (fun x hx y hy => Submodule.mem_one.mp (hInt x hx y hy)) P hP).choose_spec

end LocalDensityMass.MassFormula
