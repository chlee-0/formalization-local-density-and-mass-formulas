import LocalDensityMass.MassFormula.MassNormalization
import QuadFormsKB.Tamagawa.MassTotallyRealCore

/-! Hanke's mass of a totally definite lattice over a totally real field in
the Gan–Yu local-density normalization. -/

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.Lattices (IsIntegral IsTotallyPosDef Lat loc locAct mass std)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Fv" v => HeightOneSpectrum.adicCompletion F v
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v
local notation "ιv" v => algebraMap (𝔬 v) (Fv v)

/-- The mass of the totally definite lattice in the bilinear-density
normalization. The local factors refer to the same completion basis matrices. -/
theorem exists_mass_ganyu
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (B : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hM : M.1 = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {B.val.col i})
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (P : ∀ v : Places, GL (Fin n) (Fv v))
    (T : ∀ v : Places, QuadForm (𝔬 v) n)
    (hT : ∀ v : Places, (T v).map (ιv v) =
      ((NF.Qp v Q₀).map (ιv v)).compMat (P v).val)
    (hP : ∀ v : Places, loc v M.1 = locAct v (P v) (std v)) :
    ∃ L : ∀ v : Places, BasedLattice (𝔬 v) (Fv v) n,
      (∀ v : Places,
        (L v).gram.map (ιv v) =
          (P v).valᵀ * ((L₀.gram.map (NF.ι v)).map (ιv v)) * (P v).val ∧
        T v = DVR.dvr_ofMatrix (L v).gram) ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
        ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
          Module.finrank ℚ F *
        (M.1.toAddSubgroup.relIndex
          (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
          (((n : ℝ) + 1) / 2) *
        (∏' v : Places, LocalDensity.finitePlaceDensity (L v) (NF.π v) (NF.irreducible_π v))⁻¹ := by
  have hMi := isIntegral_of_bilinear_integral L₀ Q₀ hQ₀ M hInt
  have hMass := QuadFormsKB.Tamagawa.LatChange.massFormula_lat_totallyReal hn Q₀ hpd M hMi
  exact exists_mass_ganyu_of_mass_formula hn L₀ Q₀ hpd hQ₀ hH M B a hM hInt P T hT hP hMass

end LocalDensityMass.MassFormula
