import LocalDensityMass.MassFormula.OddCompletionDensity
import LocalDensityMass.MassFormula.PlaceResidueCharacteristic
import LocalDensityMass.LocalDensity.Odd.ResidualForm

noncomputable section

open NumberField IsDedekindDomain
open QuadFormsKB.Analysis (resChar)
open LocalDensityMass.Hanke.DVR (q)
open scoped BigOperators

namespace LocalDensityMass.QuadraticLattice

open QuadFormsKB.LocalDensity

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (M : QuadraticLattice F n) (v : HeightOneSpectrum (𝓞 F))

local notation "𝔬" => v.adicCompletionIntegers F

/-- Gan–Yu, Theorem 7.3, in separate residual products for even and odd
Jordan ranks, for a completed lattice at a place of odd residue
characteristic. -/
theorem localDensity_eq_ganYuResidualForm (hodd : resChar v ≠ 2)
    (J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v)) :
    M.localDensity v =
      (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
        (q 𝔬 : ℝ) ^ J.Nodd *
        (∏ i ∈ J.evenBlocks,
          (1 - (J.residualDiscriminantCharacter i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
            (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) *
        ∏ i ∈ J.oddBlocks, (pFactor (q 𝔬) (J.halfRank i) : ℝ) :=
  (M.localDensity_eq_ganYu v (MassFormula.isUnit_two_of_resChar_ne_two v hodd) J).trans
    J.ganYuDensity_eq_residualForm

/-- Gan–Yu, Theorem 7.3, for the local factor in the mass formula at every
finite place above an odd prime. The Jordan basis is supplied by the
completed lattice. -/
theorem exists_localDensity_eq_ganYuResidualForm {p : ℕ}
    (hv : resChar v = p) (hp : p ≠ 2) :
    ∃ J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v),
      M.localDensity v =
        (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
          (q 𝔬 : ℝ) ^ J.Nodd *
          (∏ i ∈ J.evenBlocks,
            (1 - (J.residualDiscriminantCharacter i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
              (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) *
          ∏ i ∈ J.oddBlocks, (pFactor (q 𝔬) (J.halfRank i) : ℝ) := by
  have hodd : resChar v ≠ 2 := hv.trans_ne hp
  have htwo := MassFormula.isUnit_two_of_resChar_ne_two v hodd
  obtain ⟨J, _⟩ := LocalDensity.Odd.exists_hasLocalDensity_eq_ganYu
    (M.completionGram v) (NF.π v) (NF.irreducible_π v) htwo
  exact ⟨J, M.localDensity_eq_ganYuResidualForm v hodd J⟩

end LocalDensityMass.QuadraticLattice
