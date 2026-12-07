import LocalDensityMass.MassFormula.DensityCongruence
import LocalDensityMass.MassFormula.CompletedBasisChange
import QuadFormsKB.LocalDensity.NFBridge

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB.Lattices
open QuadFormsKB.LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv

/-- Gram matrices of the same pairing on two bases of the same completed
lattice have equal finite-place density. -/
theorem completed_gram_density_eq
    (H : Matrix (Fin n) (Fin n) Fv) (P P' : GL (Fin n) Fv)
    (h : locAct v P (std v) = locAct v P' (std v))
    (L L' : BasedLattice 𝔬 Fv n)
    (hG : L.gram.map ιv = P.valᵀ * H * P.val)
    (hG' : L'.gram.map ιv = P'.valᵀ * H * P'.val) :
    LocalDensity.finitePlaceDensity L' (NF.π v) (NF.irreducible_π v) =
      LocalDensity.finitePlaceDensity L (NF.π v) (NF.irreducible_π v) := by
  obtain ⟨U, hGram⟩ :=
    exists_completed_gram_changeOfBasis v H P P' h L.gram L'.gram hG hG'
  exact LocalDensity.finitePlaceDensity_eq_of_basisChange L L' (NF.π v) (NF.irreducible_π v) U hGram

end LocalDensityMass.MassFormula
