import LocalDensityMass.MassFormula.FinitePlaceOddFormula
import LocalDensityMass.LocalDensity.Odd.ResidualSplitSign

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
local notation "κ" => IsLocalRing.ResidueField 𝔬

/-- Gan–Yu, Theorem 7.3, for every Jordan basis of the completed lattice, with the sign of
each even-rank block expressed as the split sign of its residual quadratic space. -/
theorem localDensity_eq_ganYuSplitForm (hodd : resChar v ≠ 2)
    (J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v)) :
    M.localDensity v =
      (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
        (q 𝔬 : ℝ) ^ J.Nodd *
        (∏ i ∈ J.evenBlocks,
          (1 - (J.residualSplitSign κ i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
            (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) *
        ∏ i ∈ J.oddBlocks, (pFactor (q 𝔬) (J.halfRank i) : ℝ) := by
  have hJ := M.localDensity_eq_ganYuResidualForm v hodd J
  have htwo := MassFormula.isUnit_two_of_resChar_ne_two v hodd
  have hprod :
      (∏ i ∈ J.evenBlocks,
        (1 - (J.residualDiscriminantCharacter i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
          (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) =
      ∏ i ∈ J.evenBlocks,
        (1 - (J.residualSplitSign κ i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
          (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have he : J.ganYuBlockRank i % 2 = 0 := by
      simpa only [LocalDensity.Odd.JordanBasis.evenBlocks, Finset.mem_filter,
        Finset.mem_univ, true_and] using hi
    simpa only [LocalDensity.Odd.JordanBasis.ganYuEulerBlock, if_pos he,
      LocalDensity.Odd.JordanBasis.halfRank,
      LocalDensity.Odd.JordanBasis.residualDiscriminantCharacter] using
      J.eulerBlock_eq_of_even htwo i he
  rw [hprod] at hJ
  exact hJ

/-- Gan–Yu, Theorem 7.3, with the sign of each even-rank block expressed as the
split sign of its residual quadratic space. -/
theorem exists_localDensity_eq_ganYuSplitForm {p : ℕ}
    (hv : resChar v = p) (hp : p ≠ 2) :
    ∃ J : LocalDensity.Odd.JordanBasis (M.completionGram v) (NF.π v),
      M.localDensity v =
        (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
          (q 𝔬 : ℝ) ^ J.Nodd *
          (∏ i ∈ J.evenBlocks,
            (1 - (J.residualSplitSign κ i : ℝ) * (q 𝔬 : ℝ) ^ (-(J.halfRank i : ℤ))) *
              (pFactor (q 𝔬) (J.halfRank i - 1) : ℝ)) *
          ∏ i ∈ J.oddBlocks, (pFactor (q 𝔬) (J.halfRank i) : ℝ) := by
  obtain ⟨J, _⟩ := M.exists_localDensity_eq_ganYuResidualForm v hv hp
  exact ⟨J, M.localDensity_eq_ganYuSplitForm v (hv.trans_ne hp) J⟩

end LocalDensityMass.QuadraticLattice
