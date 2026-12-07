import LocalDensityMass.LocalDensity.Odd.GramStabilizerLevelCount
import LocalDensityMass.LocalDensity.Odd.GramStabilizerResidueOrder

/-! The signed residue order evaluates the ordinary half-normalized Gram density
at every precision strictly above the attained Jordan scales. -/

noncomputable section

open LocalDensityMass Filter Topology
open LocalDensityMass.Hanke.DVR (q)
open scoped BigOperators

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] [IsDiscreteValuationRing A]
  [Fintype (IsLocalRing.ResidueField A)] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private def levelOneStabilizerEquiv (hπ : Irreducible π) :
    J.GramStabilizerAtLevel 1 ≃
      {X : J.BlockCoordinates (IsLocalRing.ResidueField A) // J.IsGramStabilizer X} := by
  let e : CongruenceRing π 1 ≃ₐ[A] IsLocalRing.ResidueField A :=
    Ideal.quotientEquivAlgOfEq A (by rw [pow_one, hπ.maximalIdeal_eq])
  refine ⟨J.mapGramStabilizer e.toAlgHom, J.mapGramStabilizer e.symm.toAlgHom, ?_, ?_⟩
  · intro X
    apply Subtype.ext
    funext i j a b
    exact e.symm_apply_apply (X.val i j a b)
  · intro X
    apply Subtype.ext
    funext i j a b
    exact e.apply_symm_apply (X.val i j a b)

/-- The count on the first quotient has the signed order of the residue blocks, with the free lower blocks included. -/
theorem gramStabilizerLevelOne_card_eq_signedOrder
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    (Nat.card (J.GramStabilizerAtLevel 1) : ℤ) =
      (q A : ℤ) ^ (∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
        Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2)) *
        ∏ i : J.ScaleIndex, J.residueBlockOrder (IsLocalRing.ResidueField A) i := by
  let k := IsLocalRing.ResidueField A
  have hπk : algebraMap A k π = 0 := by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) π = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
  have hodd : ringChar k ≠ 2 := by
    intro hc
    have hunit : IsUnit (2 : k) := by
      simpa only [map_ofNat] using htwo.map (algebraMap A k)
    let _ : CharP k (ringChar k) := ringChar.charP k
    have hz := CharP.cast_eq_zero k (ringChar k)
    rw [hc] at hz
    exact hunit.ne_zero hz
  rw [Nat.card_congr (J.levelOneStabilizerEquiv hπ),
    J.card_residueStabilizer_eq_signedOrder hπk hodd, q, Nat.card_eq_fintype_card]

/-- Above the strict cutoff, the common half-normalized sequence is constant
with a denominator of twice the residue cardinal to the orthogonal dimension. -/
theorem densitySequence_eq_levelOneStabilizer
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {m b : ℕ} (hb : b < m + 1)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    LocalDensity.densitySequence π L.gram (IsLocalRing.ResidueField A) (m + 1) =
      (Nat.card (J.GramStabilizerAtLevel 1) : ℝ) *
        (q A : ℝ) ^ (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) /
          (2 * (q A : ℝ) ^ (n * (n - 1) / 2)) := by
  let d := n * (n - 1) / 2
  let S := ∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p
  have hq_card : Fintype.card (IsLocalRing.ResidueField A) = q A :=
    Nat.card_eq_fintype_card.symm
  have hq : (q A : ℝ) ≠ 0 := by
    rw [← hq_card]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (IsLocalRing.ResidueField A) ≠ 0)
  have hcount : (LocalDensity.congruenceCount π L.gram (m + 1) : ℝ) =
      (Nat.card (J.GramStabilizerAtLevel 1) : ℝ) * (q A : ℝ) ^ (m * d + S) := by
    simpa only [d, S, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun v : ℕ => (v : ℝ))
        (J.congruenceCount_eq_levelOneStabilizer_mul_pow hπ htwo hb hscale)
  rw [LocalDensity.densitySequence, LocalDensity.unhalvedDensitySequence, hq_card, hcount]
  change (1 / 2 : ℝ) * ((q A : ℝ) ^ (-(((m + 1) * d : ℕ) : ℤ)) *
    ((Nat.card (J.GramStabilizerAtLevel 1) : ℝ) * (q A : ℝ) ^ (m * d + S))) =
    (Nat.card (J.GramStabilizerAtLevel 1) : ℝ) * (q A : ℝ) ^ S /
      (2 * (q A : ℝ) ^ d)
  have hexponent : -(((m + 1) * d : ℕ) : ℤ) + ((m * d + S : ℕ) : ℤ) =
      (S : ℤ) - (d : ℤ) := by
    push_cast
    ring
  calc
    _ = (1 / 2 : ℝ) * (Nat.card (J.GramStabilizerAtLevel 1) : ℝ) *
        ((q A : ℝ) ^ (-(((m + 1) * d : ℕ) : ℤ)) *
          (q A : ℝ) ^ ((m * d + S : ℕ) : ℤ)) := by rw [zpow_natCast]; ring
    _ = _ := by
      rw [← zpow_add₀ hq, hexponent, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
      field_simp [pow_ne_zero d hq] <;> ring

/-- The signed residue order evaluates each ordinary Gram density term above
the scale bound. -/
theorem densitySequence_eq_signedOrder
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {m b : ℕ} (hb : b < m + 1)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    LocalDensity.densitySequence π L.gram (IsLocalRing.ResidueField A) (m + 1) =
      ((q A : ℝ) ^ (∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
          Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2)) *
        (∏ i : J.ScaleIndex, (J.residueBlockOrder (IsLocalRing.ResidueField A) i : ℝ))) *
        (q A : ℝ) ^ (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) /
          (2 * (q A : ℝ) ^ (n * (n - 1) / 2)) := by
  have hcard := congrArg (fun z : ℤ => (z : ℝ))
    (J.gramStabilizerLevelOne_card_eq_signedOrder hπ htwo)
  push_cast at hcard
  rw [J.densitySequence_eq_levelOneStabilizer hπ htwo hb hscale, hcard]

/-- The half-normalized Gram sequence has the signed odd-residue density. -/
theorem hasLocalDensity_eq_signedOrder
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {b : ℕ}
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A)
      (((q A : ℝ) ^ (∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
          Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2)) *
        (∏ i : J.ScaleIndex, (J.residueBlockOrder (IsLocalRing.ResidueField A) i : ℝ))) *
        (q A : ℝ) ^ (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) /
          (2 * (q A : ℝ) ^ (n * (n - 1) / 2))) := by
  unfold LocalDensity.HasLocalDensity
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (b + 1)] with k hk
  cases k with
  | zero => omega
  | succ m =>
      exact (J.densitySequence_eq_signedOrder hπ htwo (by omega : b < m + 1) hscale).symm

end LocalDensity.Odd.JordanBasis
