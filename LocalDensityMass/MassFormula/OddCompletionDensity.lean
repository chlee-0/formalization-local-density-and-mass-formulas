import LocalDensityMass.MassFormula.LatticeLocalDensity

noncomputable section

open NumberField IsDedekindDomain

namespace LocalDensityMass.QuadraticLattice

open QuadFormsKB.LocalDensity
open LocalDensityMass.Hanke.DVR (q)
open scoped BigOperators Matrix

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (M : QuadraticLattice F n) (v : HeightOneSpectrum (𝓞 F))

local notation "𝔬" => v.adicCompletionIntegers F
local notation "κ" => IsLocalRing.ResidueField 𝔬

/-- Gan–Yu, Theorem 7.3, on any Jordan basis of the completed lattice
at a finite place of odd residue characteristic. -/
theorem localDensity_eq_ganYu (htwo : IsUnit (2 : v.adicCompletionIntegers F))
    (J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v)) :
    M.localDensity v = J.ganYuDensity :=
  LocalDensity.finitePlaceDensity_eq_ganYu _ _ (NF.irreducible_π v) htwo J

/-- Gan–Yu, Theorem 7.3, in the normalized residual-orthogonal-order
product form. -/
theorem localDensity_eq_residualProduct (htwo : IsUnit (2 : 𝔬))
    (J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v)) :
    M.localDensity v =
      (1 / 2 : ℝ) * (q 𝔬 : ℝ) ^ J.Nodd *
        ∏ i : J.ScaleIndex, (q 𝔬 : ℝ) ^ (-(J.ganYuBlockDimension i : ℤ)) *
          (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) κ //
            IsUnit U ∧ Uᵀ * J.normalizedGramOver κ i * U =
              J.normalizedGramOver κ i} : ℝ) :=
  (M.localDensity_eq_ganYu v htwo J).trans
    (LocalDensity.HasLocalDensity.unique
      (J.hasLocalDensity_eq_euler (NF.irreducible_π v) htwo)
      (J.hasLocalDensity_eq_Nodd (NF.irreducible_π v) htwo))

/-- A Jordan basis for the residual-product formula exists at every finite
place of odd residue characteristic. -/
theorem exists_localDensity_eq_residualProduct (htwo : IsUnit (2 : 𝔬)) :
    ∃ J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v),
      M.localDensity v =
        (1 / 2 : ℝ) * (q 𝔬 : ℝ) ^ J.Nodd *
          ∏ i : J.ScaleIndex, (q 𝔬 : ℝ) ^ (-(J.ganYuBlockDimension i : ℤ)) *
            (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) κ //
              IsUnit U ∧ Uᵀ * J.normalizedGramOver κ i * U =
                J.normalizedGramOver κ i} : ℝ) := by
  obtain ⟨J, _⟩ := LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu
    (M.completionGram v) (NF.π v) (NF.irreducible_π v) htwo
  exact ⟨J, M.localDensity_eq_residualProduct v htwo J⟩

/-- The signed residual Euler factor at a finite place of odd residue
characteristic, evaluated in a chosen Jordan basis. -/
theorem localDensity_eq_oddEulerValue (htwo : IsUnit (2 : v.adicCompletionIntegers F)) :
    M.localDensity v = LocalDensity.Odd.eulerValue
      (M.completionGram v) (NF.π v) (NF.irreducible_π v) htwo :=
  M.localDensity_eq_ganYu v htwo
    (LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu
      (M.completionGram v) (NF.π v) (NF.irreducible_π v) htwo).choose

end LocalDensityMass.QuadraticLattice
