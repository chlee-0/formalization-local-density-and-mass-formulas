import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula

/-! The even- and odd-rank Euler products in Gan–Yu, Theorem 7.3. -/

noncomputable section

open LocalDensityMass
open LocalDensityMass.Hanke.DVR (q)
open scoped BigOperators

namespace LocalDensity.Odd

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}

namespace JordanBasis

variable {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The occupied Jordan blocks of even rank. -/
def evenBlocks : Finset J.ScaleIndex :=
  Finset.univ.filter fun i => J.ganYuBlockRank i % 2 = 0

/-- The occupied Jordan blocks of odd rank. -/
def oddBlocks : Finset J.ScaleIndex :=
  Finset.univ.filter fun i => J.ganYuBlockRank i % 2 ≠ 0

/-- Half the rank of the block, rounded down. -/
def halfRank (i : J.ScaleIndex) : ℕ := J.ganYuBlockRank i / 2

private theorem card_evenBlocks_add_card_oddBlocks :
    J.evenBlocks.card + J.oddBlocks.card = Fintype.card J.ScaleIndex := by
  simpa only [evenBlocks, oddBlocks, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J.ScaleIndex))
      (fun i => J.ganYuBlockRank i % 2 = 0))

private theorem scaleIndex_card_pos : 0 < Fintype.card J.ScaleIndex := by
  let a : Fin n := ⟨0, L.rank_pos⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨J.scale a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩⟩

variable [IsDiscreteValuationRing A] [Fintype (IsLocalRing.ResidueField A)]

local notation "κ" => IsLocalRing.ResidueField A

open scoped Classical

/-- The quadratic character of the signed discriminant of the normalized residual Gram. -/
def residualDiscriminantCharacter (i : J.ScaleIndex) : ℤ :=
  quadraticChar κ ((-1) ^ J.halfRank i * (J.normalizedGramOver κ i).det)

private theorem prod_ganYuEulerBlock_eq :
    (∏ i : J.ScaleIndex, J.ganYuEulerBlock i) =
      (∏ i ∈ J.evenBlocks,
        (1 - (J.residualDiscriminantCharacter i : ℝ) * (q A : ℝ) ^ (-(J.halfRank i : ℤ))) *
          (pFactor (q A) (J.halfRank i - 1) : ℝ)) *
      ∏ i ∈ J.oddBlocks, (pFactor (q A) (J.halfRank i) : ℝ) := by
  calc
    _ = (∏ i ∈ J.evenBlocks, J.ganYuEulerBlock i) *
          ∏ i ∈ J.oddBlocks, J.ganYuEulerBlock i :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i => J.ganYuBlockRank i % 2 = 0) J.ganYuEulerBlock).symm
    _ = _ := by
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [ganYuEulerBlock, halfRank, residualDiscriminantCharacter, if_pos hi]
      · apply Finset.prod_congr rfl
        intro i hi
        simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [ganYuEulerBlock, halfRank, if_neg hi]

/-- Gan–Yu's density with separate Euler products for the two block parities. -/
theorem ganYuDensity_eq_residualForm :
    J.ganYuDensity =
      (2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
        (q A : ℝ) ^ J.Nodd *
        (∏ i ∈ J.evenBlocks,
          (1 - (J.residualDiscriminantCharacter i : ℝ) * (q A : ℝ) ^ (-(J.halfRank i : ℤ))) *
            (pFactor (q A) (J.halfRank i - 1) : ℝ)) *
        ∏ i ∈ J.oddBlocks, (pFactor (q A) (J.halfRank i) : ℝ) := by
  have hcard := J.card_evenBlocks_add_card_oddBlocks
  have hpos := J.scaleIndex_card_pos
  have hexp : ((Fintype.card J.ScaleIndex - 1 : ℕ) : ℤ) =
      (J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1 := by omega
  simp only [ganYuDensity, J.prod_ganYuEulerBlock_eq, ← hexp, zpow_natCast, mul_assoc]

end JordanBasis

/-- Gan–Yu, Theorem 7.3, in the even- and odd-rank residual product form. -/
theorem hasLocalDensity_ganYu_residualForm [IsDiscreteValuationRing A]
    [Fintype (IsLocalRing.ResidueField A)] (L : BasedLattice A F n)
    (π : A) (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    ∃ J : JordanBasis L π,
      LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A)
        ((2 : ℝ) ^ ((J.evenBlocks.card : ℤ) + (J.oddBlocks.card : ℤ) - 1) *
          (q A : ℝ) ^ J.Nodd *
          (∏ i ∈ J.evenBlocks,
            (1 - (J.residualDiscriminantCharacter i : ℝ) * (q A : ℝ) ^ (-(J.halfRank i : ℤ))) *
              (pFactor (q A) (J.halfRank i - 1) : ℝ)) *
          ∏ i ∈ J.oddBlocks, (pFactor (q A) (J.halfRank i) : ℝ)) := by
  obtain ⟨J, hJ⟩ := exists_hasLocalDensity_eq_ganYu L π hπ htwo
  refine ⟨J, ?_⟩
  rw [← J.ganYuDensity_eq_residualForm]
  exact hJ

end LocalDensity.Odd
