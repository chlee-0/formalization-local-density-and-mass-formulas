import LocalDensityMass.MassFormula.LocalizedFactor
import LocalDensityMass.MassFormula.LocalizedGram
import LocalDensityMass.LocalDensity.Basic.FinitePlace

/-! The attached integral bilinear Gram realizes the finite place factor
of the Hanke basis product. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.Lattices (loc locAct std)

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F
local notation "ιv" => algebraMap 𝔬 Fv
local notation "πv" => QuadFormsKB.LocalDensity.NF.π v

/-- The Hanke form and its half-normalized factor on the integral
Gram cut out by the same local basis. The finite-place dispatcher supplies
the limit on that Gram. -/
theorem exists_localized_density
    (L₀ : BasedLattice (𝓞 F) F n) (M : Submodule (𝓞 F) (Fin n → F))
    (hM : ∀ x ∈ M, ∀ y ∈ M, ∃ z : 𝓞 F,
      algebraMap (𝓞 F) F z = (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y)
    (Q₀ : QuadForm (𝓞 F) n) (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (P : GL (Fin n) Fv) (hP : loc v M = locAct v P (std v))
    (T : QuadForm 𝔬 n)
    (hT : T.map ιv = ((QuadFormsKB.LocalDensity.NF.Qp v Q₀).map ιv).compMat P.val) :
    ∃ L : BasedLattice 𝔬 Fv n,
      L.gram.map ιv =
          P.valᵀ * ((L₀.gram.map (QuadFormsKB.LocalDensity.NF.ι v)).map ιv) * P.val ∧
      T = QuadFormsKB.LocalDensity.DVR.dvr_ofMatrix L.gram ∧
      (1 / 2 : ℝ) * QuadFormsKB.LocalDensity.DVR.localDensityForm T T πv =
        (Ideal.absNorm v.asIdeal : ℝ) ^
          ((IsDiscreteValuationRing.addVal 𝔬 (2 : 𝔬)).toNat * (n * (n - 1) / 2)) *
          LocalDensity.finitePlaceDensity L πv (QuadFormsKB.LocalDensity.NF.irreducible_π v) := by
  obtain ⟨L, hGram⟩ := exists_localized_basedLattice v L₀ M hM P hP
  refine ⟨L, hGram, localized_form_eq v Q₀ L₀.gram hQ₀ P T hT L hGram, ?_⟩
  exact localized_factor_eq v Q₀ L₀.gram hQ₀ P T hT L hGram
    (LocalDensity.hasLocalDensity_finitePlaceDensity L πv
      (QuadFormsKB.LocalDensity.NF.irreducible_π v))

end LocalDensityMass.MassFormula
