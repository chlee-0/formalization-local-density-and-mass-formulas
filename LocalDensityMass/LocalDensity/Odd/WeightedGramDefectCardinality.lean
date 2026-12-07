import LocalDensityMass.LocalDensity.Odd.WeightedGramScalarFibres

/-! Independent entries and the finite cardinality of the admissible
self-adjoint weighted Gram defects. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- One representative of each transpose pair in the grouped basis,
ordered by the underlying integral basis labels. This includes the diagonal. -/
abbrev AdmissibleDefectUpperPair :=
  {p : J.GroupedIndex × J.GroupedIndex // p.1.2.val ≤ p.2.2.val}

/-- The power that annihilates the independent entry at this pair. -/
def admissibleDefectUpperScale (p : J.AdmissibleDefectUpperPair) : ℕ :=
  max p.val.1.1.val p.val.2.1.val

private theorem groupedLabel_injective :
    Function.Injective (fun a : J.GroupedIndex => a.2.val) :=
  (Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).injective

private def upperPair (a b : J.GroupedIndex) : J.AdmissibleDefectUpperPair :=
  if h : a.2.val ≤ b.2.val then ⟨(a, b), h⟩ else ⟨(b, a), (le_of_lt (lt_of_not_ge h))⟩

private theorem upperPair_comm (a b : J.GroupedIndex) :
    J.upperPair a b = J.upperPair b a := by
  rcases lt_trichotomy a.2.val b.2.val with hab | hab | hba
  · simp [upperPair, hab.le, not_le.mpr hab]
  · rw [J.groupedLabel_injective hab]
  · simp [upperPair, hba.le, not_le.mpr hba]

private theorem upperPair_scale (a b : J.GroupedIndex) :
    J.admissibleDefectUpperScale (J.upperPair a b) = max a.1.val b.1.val := by
  unfold upperPair
  split
  · rfl
  · exact max_comm _ _

private def rowCoefficient (a : J.GroupedIndex) : R :=
  algebraMap A R (J.unit a.2.val : A)

private def inverseRowCoefficient (a : J.GroupedIndex) : R :=
  algebraMap A R (↑(J.unit a.2.val)⁻¹ : A)

private theorem inverse_mul_row (a : J.GroupedIndex) :
    J.inverseRowCoefficient (R := R) a * J.rowCoefficient a = 1 := by
  rw [inverseRowCoefficient, rowCoefficient, ← map_mul, Units.inv_mul, map_one]

private theorem row_mul_inverse (a : J.GroupedIndex) :
    J.rowCoefficient (R := R) a * J.inverseRowCoefficient a = 1 := by
  rw [mul_comm, J.inverse_mul_row]

private def defectEntry (E : J.WeightedEndCoordinates R) (a b : J.GroupedIndex) : R :=
  J.weightedEndEntries E a.1 b.1 a.2 b.2

private def normalizedEntry (E : J.WeightedEndCoordinates R) (a b : J.GroupedIndex) : R :=
  J.rowCoefficient a * J.defectEntry E a b

private theorem normalizedEntry_comm (E : J.WeightedEndCoordinates R)
    (hE : J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E)
    (a b : J.GroupedIndex) : J.normalizedEntry E a b = J.normalizedEntry E b a := by
  have h := congrFun (congrFun (congrFun (congrFun hE a.1) b.1) a.2) b.2
  change J.inverseRowCoefficient a * J.defectEntry E b a * J.rowCoefficient b =
    J.defectEntry E a b at h
  unfold normalizedEntry
  rw [← h]
  calc
    _ = (J.rowCoefficient a * J.inverseRowCoefficient a) *
        (J.rowCoefficient b * J.defectEntry E b a) := by ring
    _ = _ := by rw [J.row_mul_inverse, one_mul]

/-- Multiplying each row by its normalized Gram coefficient makes a
self-adjoint defect symmetric. Its distinct entries are independent scalar
annihilators, with the same exponent on the two sides of each transpose pair. -/
def weightedGramAdmissibleDefectsEquiv :
    {E : J.WeightedEndCoordinates R //
      J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E ∧
        J.AdmissibleWeightedGramDefect E} ≃
    ((p : J.AdmissibleDefectUpperPair) →
      {z : R // (algebraMap A R π) ^ J.admissibleDefectUpperScale p * z = 0}) := by
  let t := algebraMap A R π
  let entry (f : (p : J.AdmissibleDefectUpperPair) →
      {z : R // t ^ J.admissibleDefectUpperScale p * z = 0})
      (a b : J.GroupedIndex) : R := (f (J.upperPair a b)).val
  let normalize (E : {E : J.WeightedEndCoordinates R //
      J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E ∧
        J.AdmissibleWeightedGramDefect E}) (p : J.AdmissibleDefectUpperPair) :
      {z : R // t ^ J.admissibleDefectUpperScale p * z = 0} := by
    refine ⟨J.normalizedEntry E.val p.val.1 p.val.2, ?_⟩
    unfold normalizedEntry
    rw [mul_left_comm]
    exact mul_eq_zero_of_right _ (E.property.2 p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2)
  let reconstruct (f : (p : J.AdmissibleDefectUpperPair) →
      {z : R // t ^ J.admissibleDefectUpperScale p * z = 0}) :
      J.WeightedEndCoordinates R :=
    fun i j a b => J.inverseRowCoefficient ⟨i, a⟩ * entry f ⟨i, a⟩ ⟨j, b⟩
  refine ⟨normalize, fun f => ⟨reconstruct f, ?_, ?_⟩, ?_, ?_⟩
  · funext i j a b
    let x : J.GroupedIndex := ⟨i, a⟩
    let y : J.GroupedIndex := ⟨j, b⟩
    change J.inverseRowCoefficient x * (J.inverseRowCoefficient y * entry f y x) *
      J.rowCoefficient y = J.inverseRowCoefficient x * entry f x y
    have h : entry f y x = entry f x y := by
      unfold entry
      rw [J.upperPair_comm y x]
    rw [h]
    calc
      _ = (J.inverseRowCoefficient y * J.rowCoefficient y) *
          (J.inverseRowCoefficient x * entry f x y) := by ring
      _ = _ := by rw [J.inverse_mul_row, one_mul]
  · intro i j a b
    let x : J.GroupedIndex := ⟨i, a⟩
    let y : J.GroupedIndex := ⟨j, b⟩
    have hz : t ^ max i.val j.val * entry f x y = 0 := by
      change t ^ max x.1.val y.1.val * entry f x y = 0
      rw [← J.upperPair_scale x y]
      exact (f (J.upperPair x y)).property
    change t ^ max i.val j.val * (J.inverseRowCoefficient x * entry f x y) = 0
    rw [mul_left_comm, hz, mul_zero]
  · intro E
    apply Subtype.ext
    funext i j a b
    let x : J.GroupedIndex := ⟨i, a⟩
    let y : J.GroupedIndex := ⟨j, b⟩
    change J.inverseRowCoefficient x * entry (normalize E) x y = J.defectEntry E.val x y
    have h : entry (normalize E) x y = J.normalizedEntry E.val x y := by
      change J.normalizedEntry E.val (J.upperPair x y).val.1 (J.upperPair x y).val.2 = _
      unfold upperPair
      split
      · rfl
      · exact J.normalizedEntry_comm E.val E.property.1 y x
    rw [h, normalizedEntry, ← mul_assoc, J.inverse_mul_row, one_mul]
  · intro f
    funext p
    apply Subtype.ext
    change J.rowCoefficient p.val.1 * (J.inverseRowCoefficient p.val.1 *
      entry f p.val.1 p.val.2) = (f p).val
    have hp : J.upperPair p.val.1 p.val.2 = p := by
      apply Subtype.ext
      simp [upperPair, p.property]
    rw [← mul_assoc, J.row_mul_inverse, one_mul]
    unfold entry
    rw [hp]

/-- The exact number of admissible self-adjoint defects in the congruence quotient, including empty rank and scales equal to the level. -/
theorem weightedGramAdmissibleDefects_card
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hπ : Irreducible π) {r : ℕ} (hscale : ∀ i : J.ScaleIndex, i.val ≤ r) :
    Nat.card {E : J.WeightedEndCoordinates (CongruenceRing π r) //
      J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E ∧
        J.AdmissibleWeightedGramDefect E} =
      LocalDensityMass.Hanke.DVR.q A ^ ∑ p : J.AdmissibleDefectUpperPair,
        J.admissibleDefectUpperScale p := by
  classical
  rw [Nat.card_congr J.weightedGramAdmissibleDefectsEquiv, Nat.card_pi]
  have h (p : J.AdmissibleDefectUpperPair) :
      Nat.card {z : CongruenceRing π r // (algebraMap A (CongruenceRing π r) π) ^
        J.admissibleDefectUpperScale p * z = 0} =
        LocalDensityMass.Hanke.DVR.q A ^ J.admissibleDefectUpperScale p :=
    congruenceRing_powAnnihilator_card hπ (max_le (hscale p.val.1.1) (hscale p.val.2.1))
  simp_rw [h]
  rw [Finset.prod_pow_eq_pow_sum]

end LocalDensity.Odd.JordanBasis
