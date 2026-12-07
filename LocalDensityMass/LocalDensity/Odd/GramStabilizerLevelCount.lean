import LocalDensityMass.LocalDensity.Odd.GramStabilizerIdentityFibre
import LocalDensityMass.LocalDensity.Odd.GroupedGramBasisTransport
import Mathlib.Order.Sym2
import Mathlib.Data.Sym.Card

/-! Count the divided stabilizer at positive levels and recover the
ordinary Gram count above all attained scales. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private theorem square_index_split (n : ℕ) :
    n * n = (n + 1).choose 2 + n * (n - 1) / 2 := by
  -- The same arithmetic as in gram_index_split.
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
  have h₁ := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have h₂ := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h₂ ⊢
    nlinarith [h₁, h₂]

/-- There is one parameter for each strict upper pair of basis labels. -/
theorem stabilizerStrictUpperPair_card :
    Nat.card J.StabilizerStrictUpperPair = n * (n - 1) / 2 := by
  classical
  let labels : J.GroupedIndex ≃ Fin n :=
    Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let e : J.StabilizerStrictUpperPair ≃ {p : Fin n × Fin n // ¬ p.1 ≤ p.2} :=
    ((Equiv.prodCongr labels labels).trans (Equiv.prodComm (Fin n) (Fin n))).subtypeEquiv
      (fun p => by
        change p.1.2.val < p.2.2.val ↔ ¬ p.2.2.val ≤ p.1.2.val
        exact lt_iff_not_ge)
  have hWeak : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = (n + 1).choose 2 := by
    have h := Fintype.card_congr (Sym2.sortEquiv (α := Fin n))
    rw [Sym2.card, Fintype.card_fin] at h
    exact h.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hWeak,
    Fintype.card_prod, Fintype.card_fin, square_index_split]
  omega

/-- Points of the divided stabilizer over the level quotient. -/
abbrev GramStabilizerAtLevel (m : ℕ) :=
  {S : J.BlockCoordinates (CongruenceRing π m) // J.IsGramStabilizer S}

variable [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]

open LocalDensityMass.Hanke.DVR (q)

/-- Each positive successor multiplies the full stabilizer count by
the residue cardinal raised to the orthogonal dimension. -/
theorem gramStabilizer_card_succ (hπ : Irreducible π) (htwo : IsUnit (2 : A))
    {m : ℕ} (hm : 0 < m) :
    Nat.card (J.GramStabilizerAtLevel (m + 1)) =
      Nat.card (J.GramStabilizerAtLevel m) * q A ^ (n * (n - 1) / 2) := by
  classical
  have : Finite (CongruenceRing π m) := LocalDensityMass.Hanke.DVR.finite_quot_pow π hπ m
  have : Finite (CongruenceRing π (m + 1)) :=
    LocalDensityMass.Hanke.DVR.finite_quot_pow π hπ (m + 1)
  let _ : Fintype (J.GramStabilizerAtLevel m) := Fintype.ofFinite _
  have hcard (X : J.GramStabilizerAtLevel m) :
      Nat.card {Y // J.gramStabilizerSucc m Y = X} = q A ^ (n * (n - 1) / 2) := by
    rw [J.gramStabilizerSuccFibre_card hπ htwo hm X, J.stabilizerStrictUpperPair_card]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (J.gramStabilizerSucc m)), Nat.card_sigma]
  simp only [hcard, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]

/-- Iterate the literal successor count from the first quotient. -/
theorem gramStabilizer_card_iterate (hπ : Irreducible π) (htwo : IsUnit (2 : A)) (m : ℕ) :
    Nat.card (J.GramStabilizerAtLevel (m + 1)) =
      Nat.card (J.GramStabilizerAtLevel 1) * q A ^ (m * (n * (n - 1) / 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [J.gramStabilizer_card_succ hπ htwo (Nat.succ_pos m), ih,
        Nat.succ_mul, pow_add, mul_assoc]

/-- The ordinary count at precision `m+1` above the attained scales, with the
level-one stabilizer and the minimum-scale sum. -/
theorem congruenceCount_eq_levelOneStabilizer_mul_pow
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {m b : ℕ} (hb : b < m + 1)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    LocalDensity.congruenceCount π L.gram (m + 1) =
      Nat.card (J.GramStabilizerAtLevel 1) *
        q A ^ (m * (n * (n - 1) / 2) + ∑ p : J.AdmissibleDefectUpperPair,
          J.admissibleDefectLowerScale p) := by
  rw [J.congruenceCount_eq_stabilizer_mul_minimumScale hπ htwo hb hscale,
    J.gramStabilizer_card_iterate hπ htwo m, mul_assoc, ← pow_add]

end LocalDensity.Odd.JordanBasis
