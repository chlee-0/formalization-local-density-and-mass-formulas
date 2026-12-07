import LocalDensityMass.MassFormula.LatticeDensity
import LocalDensityMass.MassFormula.LocalForm
import LocalDensityMass.MassFormula.LocalizedFactor
import LocalDensityMass.MassFormula.LocalProductConvergence
import LocalDensityMass.MassFormula.RamificationConvergence
import LocalDensityMass.LocalDensity.Basic.FinitePlace

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.Lattices (Lat loc locAct std)
open QuadFormsKB.LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- The Euler product of the completed-lattice densities converges: the
quadratic-polynomial self-densities are multipliable, and conversion to
bilinear Gram counts multiplies by a correction supported at places above two. -/
theorem multipliable_latticeLocalDensity
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hQnd : Q₀.Nondegenerate)
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    Multipliable (fun v : Places => latticeLocalDensity v L₀ M hInt) := by
  let P (v : Places) : GL (Fin n) (Fv v) :=
    completedBasisMatrix v M (completedLatticeBasis v M)
  have hP (v : Places) : loc v M.1 = locAct v (P v) (std v) :=
    loc_eq_completedBasisMatrix v M (completedLatticeBasis v M)
  let G (v : Places) : BasedLattice (𝔬 v) (Fv v) n :=
    completedBasisGram v L₀ M hInt (P v) (hP v)
  let T (v : Places) : QuadForm (𝔬 v) n := DVR.dvr_ofMatrix (G v).gram
  have hGram (v : Places) :
      (G v).gram.map (ιv v) =
        (P v).valᵀ * ((L₀.gram.map (NF.ι v)).map (ιv v)) * (P v).val :=
    completedBasisGram_map v L₀ M hInt (P v) (hP v)
  have hT (v : Places) : (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val :=
    local_form_map_eq v L₀ Q₀ hQ₀ (P v) (G v) (hGram v)
  let f (v : Places) : ℝ := (1 / 2 : ℝ) * DVR.localDensityForm (T v) (T v) (NF.π v)
  have hf : Multipliable f :=
    multipliable_localDensityForm (by omega) (by omega) Q₀ hQnd M P T hT hP
  apply multipliable_of_ramification_correction (n * (n - 1) / 2) f _ hf
  intro v
  exact localized_factor_eq v Q₀ L₀.gram hQ₀ (P v) (T v) (hT v) (G v) (hGram v)
    (LocalDensity.hasLocalDensity_finitePlaceDensity (G v) (NF.π v) (NF.irreducible_π v))

end LocalDensityMass.MassFormula
