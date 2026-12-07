import LocalDensityMass.LocalDensity.Odd.GroupedGramCongruenceCount

/-! Compare the weighted matrix fibre and self-adjoint defect exponents. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The minimum scale of a pair of basis labels, including the
diagonal. -/
def admissibleDefectLowerScale (p : J.AdmissibleDefectUpperPair) : ℕ :=
  min p.val.1.1.val p.val.2.1.val

/-- The ordered positive gaps account for the difference between the sums of
the maximum and minimum scales on the upper pairs. -/
theorem weightedFibre_add_minimumScale_eq_defect :
    (∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val)) +
      (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) =
        ∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectUpperScale p := by
  classical
  let upper (p : J.EntryIndex) : Prop := p.1.2.val ≤ p.2.2.val
  let gap (p : J.EntryIndex) : ℕ := p.2.1.val - p.1.1.val
  have sumUpper (f : J.EntryIndex → ℕ) :
      (∑ p : J.EntryIndex, (if upper p then f p else 0)) =
        ∑ p : J.AdmissibleDefectUpperPair, f p.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp [upper]) _
  have sumSplit :
      (∑ p : J.EntryIndex, gap p) =
        (∑ p : J.EntryIndex, (if upper p then gap p else 0)) +
          ∑ p : J.EntryIndex, (if upper p then 0 else gap p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : upper p <;> simp [hp]
  have sumSwap :
      (∑ p : J.EntryIndex, (if upper p then 0 else gap p)) =
        ∑ p : J.EntryIndex, (if upper p then gap p.swap else 0) := by
    apply Fintype.sum_equiv (Equiv.prodComm J.GroupedIndex J.GroupedIndex)
    intro p
    change (if upper p then 0 else gap p) = (if upper p.swap then gap p else 0)
    by_cases hp : upper p
    · by_cases hs : upper p.swap
      · have he : p.1.2.val = p.2.2.val := le_antisymm hp hs
        have hsc := congrArg J.scale he
        rw [p.1.2.property, p.2.2.property] at hsc
        have hg : gap p = 0 := by simp [gap, hsc]
        simp [hp, hs, hg]
      · simp [hp, hs]
    · have hs : upper p.swap := le_of_lt (lt_of_not_ge hp)
      simp [hp, hs]
  change (∑ p : J.EntryIndex, gap p) +
    (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) = _
  rw [sumSplit, sumSwap, sumUpper gap, sumUpper (fun p => gap p.swap),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change p.val.2.1.val - p.val.1.1.val + (p.val.1.1.val - p.val.2.1.val) +
    min p.val.1.1.val p.val.2.1.val = max p.val.1.1.val p.val.2.1.val
  omega

/-- Cancel the common positive power in the natural cardinal identity. -/
theorem cancel_weightedGramFibre_power (q ordinary stabilizer : ℕ) (hq : 0 < q)
    (hcount : ordinary * q ^ (∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val)) =
      stabilizer * q ^ (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectUpperScale p)) :
    ordinary = stabilizer * q ^ (∑ p : J.AdmissibleDefectUpperPair,
      J.admissibleDefectLowerScale p) := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hq (∑ p : J.EntryIndex, (p.2.1.val - p.1.1.val)))
  rw [hcount, ← J.weightedFibre_add_minimumScale_eq_defect, pow_add]
  ac_rfl

/-- The ordinary grouped count is the same-level divided stabilizer
count times the power given by the upper-pair minimum scales. -/
theorem groupedGramCongruence_card
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {r b : ℕ} (hb : b < r)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    Nat.card (J.GroupedGramSolutions r) =
      Nat.card {S : J.BlockCoordinates (CongruenceRing π r) // J.IsGramStabilizer S} *
        LocalDensityMass.Hanke.DVR.q A ^ (∑ p : J.AdmissibleDefectUpperPair,
          J.admissibleDefectLowerScale p) := by
  exact J.cancel_weightedGramFibre_power _ _ _
    (Nat.card_pos (α := IsLocalRing.ResidueField A))
    (J.groupedGramCongruence_count_identity hπ htwo hb hscale)

end LocalDensity.Odd.JordanBasis
