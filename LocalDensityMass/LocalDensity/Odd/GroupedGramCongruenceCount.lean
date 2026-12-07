import LocalDensityMass.LocalDensity.Odd.WeightedGramOrdinaryLift
import LocalDensityMass.LocalDensity.Odd.WeightedEndFibres
import LocalDensityMass.LocalDensity.Odd.WeightedGramDefectCardinality

/-! Count the ordinary grouped Gram solutions through the full
weighted determinant open in the congruence quotient. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- All ordinary solutions of the grouped Gram equation. -/
abbrev GroupedGramSolutions (r : ℕ) :=
  {X : Matrix J.GroupedIndex J.GroupedIndex (CongruenceRing π r) //
    Xᵀ * J.groupedGram (CongruenceRing π r) * X = J.groupedGram (CongruenceRing π r)}

/-- The ordinary equation on the weighted determinant open. -/
abbrev WeightedGramSolutions (r : ℕ) :=
  {W : J.WeightedEndCoordinates (CongruenceRing π r) //
    IsUnit (J.weightedUnitDet (J.weightedEndEntries W)) ∧
      (J.weightedEnd (J.weightedEndEntries W))ᵀ * J.groupedGram (CongruenceRing π r) *
        J.weightedEnd (J.weightedEndEntries W) = J.groupedGram (CongruenceRing π r)}

private def ordinaryGramSolution {r : ℕ} (W : J.WeightedGramSolutions r) :
    J.GroupedGramSolutions r :=
  ⟨J.weightedEnd (J.weightedEndEntries W.val), W.property.2⟩

variable [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]

private def weightedGramSolutionFibreEquiv {r : ℕ}
    (hπ : Irreducible π) (hscale : ∀ i : J.ScaleIndex, i.val < r)
    (X : J.GroupedGramSolutions r) :
    {W : J.WeightedGramSolutions r // J.ordinaryGramSolution W = X} ≃
      J.WeightedEndFibre X.val where
  toFun W := ⟨W.val.val, congrArg Subtype.val W.property⟩
  invFun W :=
    have hG : (J.weightedEnd (J.weightedEndEntries W.val))ᵀ *
        J.groupedGram (CongruenceRing π r) * J.weightedEnd (J.weightedEndEntries W.val) =
          J.groupedGram (CongruenceRing π r) := by
      rw [W.property]
      exact X.property
    ⟨⟨W.val, J.weightedUnitDet_isUnit_of_groupedGramCongruence hπ hscale W.val hG, hG⟩,
      Subtype.ext W.property⟩
  left_inv W := Subtype.ext (Subtype.ext rfl)
  right_inv W := Subtype.ext rfl

/-- Count the whole weighted determinant open over the ordinary
solutions. Every fibre has the same cardinal at the strict scale cutoff. -/
theorem weightedGramSolutions_card {r : ℕ} (hπ : Irreducible π)
    (hscale : ∀ i : J.ScaleIndex, i.val < r) :
    Nat.card (J.WeightedGramSolutions r) = Nat.card (J.GroupedGramSolutions r) *
      LocalDensityMass.Hanke.DVR.q A ^ ∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val) := by
  classical
  let Q := CongruenceRing π r
  have : Finite Q := LocalDensityMass.Hanke.DVR.finite_quot_pow π hπ r
  have : Finite (J.WeightedEndCoordinates Q) := by
    change Finite (J.BlockCoordinates Q)
    infer_instance
  let _ : Fintype (J.GroupedGramSolutions r) := Fintype.ofFinite _
  have hcard (X : J.GroupedGramSolutions r) :
      Nat.card {W : J.WeightedGramSolutions r // J.ordinaryGramSolution W = X} =
        LocalDensityMass.Hanke.DVR.q A ^ ∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val) :=
    (Nat.card_congr (J.weightedGramSolutionFibreEquiv hπ hscale X)).trans
      (J.weightedEndFibre_card hπ (fun i => (hscale i).le) X.val
        (J.exists_weightedEnd_groupedGramCongruence hπ.ne_zero hscale X.val X.property))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (J.ordinaryGramSolution (r := r))), Nat.card_sigma]
  simp only [hcard, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-- The ordinary grouped count and the divided stabilizer count give the same
weighted total, with the matrix fibre and defect exponents. -/
theorem groupedGramCongruence_count_identity (hπ : Irreducible π) (htwo : IsUnit (2 : A))
    {r b : ℕ} (hb : b < r) (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    Nat.card (J.GroupedGramSolutions r) *
      LocalDensityMass.Hanke.DVR.q A ^ (∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val)) =
    Nat.card {S : J.BlockCoordinates (CongruenceRing π r) // J.IsGramStabilizer S} *
      LocalDensityMass.Hanke.DVR.q A ^ ∑ p : J.AdmissibleDefectUpperPair,
        J.admissibleDefectUpperScale p := by
  have hweighted := J.weightedGramSolutions_card hπ (fun i => (hscale i).trans_lt hb)
  rw [← hweighted]
  let e := J.weightedGramCongruenceCorrectionEquiv hπ.ne_zero htwo hb hscale
  rw [Nat.card_congr e, Nat.card_prod,
    J.weightedGramAdmissibleDefects_card hπ (fun i => (hscale i).trans hb.le)]

end LocalDensity.Odd.JordanBasis
