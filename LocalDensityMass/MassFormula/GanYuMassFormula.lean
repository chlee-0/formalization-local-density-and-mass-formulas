import LocalDensityMass.MassFormula.MassGanYu
import LocalDensityMass.MassFormula.PseudoBasis
import LocalDensityMass.MassFormula.LatticeDensityInvariance
import LocalDensityMass.MassFormula.LatticeDensityConvergence
import LocalDensityMass.MassFormula.LocalForm

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.Lattices (IsTotallyPosDef Lat loc locAct mass std genusClasses genusClasses_finite)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- Gan–Yu, Theorem 10.20, in the orthogonal case for a totally positive
definite integral bilinear lattice over a totally real number field.
The finite factors are densities of the completed lattices, and the
index is that of the lattice in its half-polar dual. Both the Euler product
and finiteness of the genus are asserted. -/
theorem mass_eq_ganYu_localDensityProduct
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    Multipliable (fun v : Places => latticeLocalDensity v L₀ M hInt) ∧
      (genusClasses (formF Q₀) M).Finite ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
      ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
        Module.finrank ℚ F *
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
        (((n : ℝ) + 1) / 2) *
      (∏' v : Places, latticeLocalDensity v L₀ M hInt)⁻¹ := by
  have hQnd : Q₀.Nondegenerate := QuadFormsKB.Tamagawa.nondegenerate_of_map hpd.nondegenerate
  refine ⟨multipliable_latticeLocalDensity hn L₀ Q₀ hQnd hQ₀ M hInt,
    genusClasses_finite hpd M (isIntegral_of_bilinear_integral L₀ Q₀ hQ₀ M hInt), ?_⟩
  obtain ⟨B, a, hM⟩ := exists_pseudobasis (by omega : 0 < n) M
  let P (v : Places) : GL (Fin n) (Fv v) :=
    completedBasisMatrix v M (completedLatticeBasis v M)
  have hP (v : Places) : loc v M.1 = locAct v (P v) (std v) :=
    loc_eq_completedBasisMatrix v M (completedLatticeBasis v M)
  let G (v : Places) : BasedLattice (𝔬 v) (Fv v) n :=
    completedBasisGram v L₀ M hInt (P v) (hP v)
  let T (v : Places) : QuadForm (𝔬 v) n := DVR.dvr_ofMatrix (G v).gram
  have hT (v : Places) : (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val :=
    local_form_map_eq v L₀ Q₀ hQ₀ (P v) (G v)
      (completedBasisGram_map v L₀ M hInt (P v) (hP v))
  obtain ⟨L, hL, hMass⟩ :=
    exists_mass_ganyu hn L₀ Q₀ hpd hQ₀ hH M B a hM hInt P T hT hP
  have hdensity : (fun v : Places => latticeLocalDensity v L₀ M hInt) =
      fun v => LocalDensity.finitePlaceDensity (L v) (NF.π v) (NF.irreducible_π v) :=
    funext fun v => latticeLocalDensity_eq_of_basisGram v L₀ M hInt (P v) (hP v) (L v) (hL v).1
  rw [hdensity]
  exact hMass

end LocalDensityMass.MassFormula
