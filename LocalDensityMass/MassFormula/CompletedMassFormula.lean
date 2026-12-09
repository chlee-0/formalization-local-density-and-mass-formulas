import LocalDensityMass.MassFormula.LocalDensityBridge
import LocalDensityMass.MassFormula.FinitePlaceDyadicFormula
import LocalDensityMass.MassFormula.PlaceResidueCharacteristic

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace LocalDensityMass.QuadraticLattice

open QuadFormsKB (QuadForm)
open QuadFormsKB.HilbertModular (formF)
open QuadFormsKB.Lattices (IsTotallyPosDef Lat mass genusClasses)
open QuadFormsKB.OMeara (dual)
open LocalDensityMass.MassFormula (ganYuEvenDegreeRatio ganYuOddDegreeRatio)

variable {F : Type} [Field F] [NumberField F]

local notation "Places" => HeightOneSpectrum (𝓞 F)

section LocalFactors

variable {n : ℕ}

/-- The explicit Euler factor of a completed integral lattice at an
arbitrary finite place, using the canonical dyadic completion algebra
at places above two. -/
def completedEulerFactor (M : QuadraticLattice F n) (v : Places) : ℝ :=
  M.eulerFactor v fun htwo => DyadicCompletion.ofResidueCharTwo v
    ((MassFormula.resChar_eq_two_iff_not_isUnit_two v).mpr htwo)

/-- Each explicit Euler factor is the same local density that enters the
mass formula. -/
theorem localDensity_eq_completedEulerFactor (M : QuadraticLattice F n) (v : Places) :
    M.localDensity v = M.completedEulerFactor v :=
  M.localDensity_eq_eulerFactor v fun htwo => DyadicCompletion.ofResidueCharTwo v
    ((MassFormula.resChar_eq_two_iff_not_isUnit_two v).mpr htwo)

end LocalFactors

variable [IsTotallyReal F] {n : ℕ}

/-- The Smith–Minkowski–Siegel mass formula with every finite-place
factor evaluated by its closed formula: Gan–Yu, Theorem 7.3, at odd
places, and Theorem 8.1 at dyadic places. -/
theorem mass_eq_completedEulerFactors
    (hn : 3 ≤ n)
    (L₀ : BasedLattice (𝓞 F) F n)
    (Q₀ : QuadForm (𝓞 F) n) (hpd : IsTotallyPosDef (formF Q₀))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • L₀.gram)
    (hH : IsUnit (L₀.gram.map (algebraMap (𝓞 F) F)).det)
    (M : Lat F n)
    (hInt : ∀ x ∈ M.1, ∀ y ∈ M.1,
      (L₀.gram.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    let K : QuadraticLattice F n := ⟨L₀, M, hInt⟩
    Multipliable (fun v : Places => K.completedEulerFactor v) ∧
      (genusClasses (formF Q₀) M).Finite ∧
      mass (formF Q₀) M = |(discr F : ℝ)| ^ (((n : ℝ) * (n - 1) / 4)) *
      ((if n % 2 = 0 then ganYuEvenDegreeRatio (n / 2 - 1) else ganYuOddDegreeRatio (n / 2))⁻¹) ^
        Module.finrank ℚ F *
      (M.1.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm M.1).toAddSubgroup : ℝ) ^
        (((n : ℝ) + 1) / 2) *
      (∏' v : Places, K.completedEulerFactor v)⁻¹ :=
  mass_eq_eulerFactors hn L₀ Q₀ hpd hQ₀ hH M hInt
    (fun v htwo => DyadicCompletion.ofResidueCharTwo v
      ((MassFormula.resChar_eq_two_iff_not_isUnit_two v).mpr htwo))

end LocalDensityMass.QuadraticLattice
