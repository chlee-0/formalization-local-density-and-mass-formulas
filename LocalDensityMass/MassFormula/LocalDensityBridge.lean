import LocalDensityMass.MassFormula.DyadicCompletionDensity
import LocalDensityMass.MassFormula.OddCompletionDensity
import LocalDensityMass.MassFormula.GanYuMassFormula

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.QuadraticLattice

open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.Lattices (IsTotallyPosDef Lat mass genusClasses)
open QuadFormsKB.LocalDensity
open QuadFormsKB.OMeara (dual)
open LocalDensityMass.MassFormula (ganYuEvenDegreeRatio ganYuOddDegreeRatio)

variable {F : Type} [Field F] [NumberField F]
local notation "Places" => HeightOneSpectrum (𝓞 F)

section LocalFactors

variable {n : ℕ}

/-- Euler factor at a finite place, using Gan–Yu in odd residue
characteristic and the closed dyadic formula at places above two. -/
def eulerFactor (M : QuadraticLattice F n) (v : Places)
    (H : ¬ IsUnit (2 : v.adicCompletionIntegers F) → DyadicCompletion v) : ℝ := by
  classical
  exact if htwo : IsUnit (2 : v.adicCompletionIntegers F) then
    LocalDensity.Odd.eulerValue (M.completionGram v) (NF.π v)
      (NF.irreducible_π v) htwo
  else M.dyadicEulerValue v (H htwo)

/-- The same local density object gives both explicit Euler factors. -/
theorem localDensity_eq_eulerFactor (M : QuadraticLattice F n) (v : Places)
    (H : ¬ IsUnit (2 : v.adicCompletionIntegers F) → DyadicCompletion v) :
    M.localDensity v = M.eulerFactor v H := by
  classical
  by_cases htwo : IsUnit (2 : v.adicCompletionIntegers F)
  · rw [eulerFactor, dif_pos htwo]
    exact M.localDensity_eq_oddEulerValue v htwo
  · rw [eulerFactor, dif_neg htwo]
    exact M.localDensity_eq_dyadicEulerValue v (H htwo)

end LocalFactors

variable [IsTotallyReal F] {n : ℕ}

/-- Gan–Yu, Theorem 10.20, expressed in terms of the basis-independent local
density of the integral quadratic lattice at each finite place. -/
theorem mass_eq_localDensity
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    let K : QuadraticLattice F n := ⟨L₀, M, hInt⟩
    Multipliable (fun v : Places => K.localDensity v) ∧
      (genusClasses (formF Q₀) M).Finite ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
      ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
        Module.finrank ℚ F *
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
        (((n : ℝ) + 1) / 2) *
      (∏' v : Places, K.localDensity v)⁻¹ :=
  LocalDensityMass.MassFormula.mass_eq_ganYu_localDensityProduct hn L₀ Q₀ hpd hQ₀ hH M hInt

/-- The explicit mass formula, conditional only on the identification of
the dyadic completions, with each finite factor evaluated by the appropriate
closed formula. -/
theorem mass_eq_eulerFactors
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F))
    (H : ∀ v : Places, ¬ IsUnit (2 : v.adicCompletionIntegers F) → DyadicCompletion v) :
    let K : QuadraticLattice F n := ⟨L₀, M, hInt⟩
    Multipliable (fun v : Places => K.eulerFactor v (H v)) ∧
      (genusClasses (formF Q₀) M).Finite ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
      ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
        Module.finrank ℚ F *
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
        (((n : ℝ) + 1) / 2) *
      (∏' v : Places, K.eulerFactor v (H v))⁻¹ := by
  let K : QuadraticLattice F n := ⟨L₀, M, hInt⟩
  have h : (fun v : Places => K.localDensity v) =
      (fun v : Places => K.eulerFactor v (H v)) :=
    funext fun v => K.localDensity_eq_eulerFactor v (H v)
  have hm := mass_eq_localDensity hn L₀ Q₀ hpd hQ₀ hH M hInt
  change Multipliable (fun v : Places => K.localDensity v) ∧ _ at hm
  rw [h] at hm
  exact hm

end LocalDensityMass.QuadraticLattice
