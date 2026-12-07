import LocalDensityMass.Invariants.NormIndexFormula
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalInvariants
import TauCeti.RingTheory.Length

/-! The primed norm-index calculation in Proposition 7.3. The restriction
to the X_i uses the map modulo 2π^i with the Q. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "q" => Nat.card κ
local notation "ν'" => L.radicalNormExponent π D.uniformizer_irreducible
local notation "ω'" => L.radicalWeightExponent π D.uniformizer_irreducible

/-- The X_i viewed inside A_i. -/
abbrev pairingRadicalIn (i : ℕ) : Submodule A ↥(L.pairingLattice π i) :=
  (L.pairingRadicalLattice π i).comap (L.pairingLattice π i).subtype

local instance (i : ℕ) : AddCommGroup ↥(L.pairingRadicalIn D i) :=
  Submodule.addCommGroup (L.pairingRadicalIn D i)

/-- The quotient X_i/(B_i ∩ X_i). -/
abbrev RadicalNormCongruenceQuotient (i : ℕ) :=
  ↥(L.pairingRadicalIn D i) ⧸ (L.normLatticeIn D i).comap (L.pairingRadicalIn D i).subtype

private def radicalNormResidue (i : ℕ) :
    ↥(L.pairingRadicalIn D i) →+ (A ⧸ Ideal.span {2 * π ^ i}) :=
  (L.normResidue D i).comp (L.pairingRadicalIn D i).subtype.toAddMonoidHom

private theorem radicalNormResidue_range (i : ℕ) :
    (L.radicalNormResidue D i).range = (L.normGroup (L.pairingRadicalLattice π i)).map
      (Ideal.Quotient.mk (Ideal.span {2 * π ^ i})).toAddMonoidHom := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    let y : L.pairingRadicalLattice π i := ⟨x.val.val, x.property⟩
    exact ⟨L.Q y, (L.mem_normGroup_iff _ _).mpr ⟨y, 0, by simp, by simp⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, c, hc, rfl⟩ := (L.mem_normGroup_iff _ _).mp hb
    refine ⟨⟨⟨x.val, x.property.1⟩, x.property⟩, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x) =
      Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x + 2 * c)
    have hz : Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (2 * c) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      exact mul_dvd_mul_left 2 ((pow_dvd_pow π (Nat.le_succ i)).trans
        (Ideal.mem_span_singleton.mp (L.pairingRadicalLattice_scaleIdeal_le π i hc)))
    rw [map_add, hz, add_zero]

private def radicalNormCongruenceEquiv (i : ℕ) :
    L.RadicalNormCongruenceQuotient D i ≃+ (L.radicalNormResidue D i).range := by
  let P := (L.normLatticeIn D i).comap (L.pairingRadicalIn D i).subtype
  have hker : (L.radicalNormResidue D i).ker = P.toAddSubgroup := by
    ext x
    change x.val ∈ (L.normResidue D i).ker ↔ x.val ∈ L.normLatticeIn D i
    simp only [L.normResidue_ker D i, Submodule.mem_toAddSubgroup]
  change (↥(L.pairingRadicalIn D i) ⧸ P.toAddSubgroup) ≃+ _
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivRange (L.radicalNormResidue D i))

private theorem radicalWeight_parity_or_above (i : ℕ) :
    e + i ≤ ω' i ∨ (ω' i - ν' i) % 2 = 1 := by
  let S := L.pairingRadicalLattice π i
  by_cases he : L.weightIdeal S π = Ideal.span {(2 : A)} * L.scaleIdeal S
  · left
    apply (DVR.span_pow_le_span_pow_iff π D.uniformizer_irreducible (ω' i) (e + i)).mp
    rw [← L.radicalWeightIdeal_eq π D.uniformizer_irreducible i, he]
    calc
      _ ≤ Ideal.span {(2 : A)} * Ideal.span {π ^ i} :=
        Ideal.mul_mono_right ((L.pairingRadicalLattice_scaleIdeal_le π i).trans
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ i))))
      _ = Ideal.span {π ^ (e + i)} := by
        rw [Ideal.span_singleton_mul_span_singleton, D.two_eq, mul_assoc, ← pow_add,
          Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]
  · right
    obtain ⟨j, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (L.radicalNormGenerator_ne_zero π D.uniformizer_irreducible i) D.uniformizer_irreducible
    have hj : j = ν' i := ENat.natCast_inj.mp
      ((IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible j h).symm.trans
        (L.radicalNormGenerator_valuation π D.uniformizer_irreducible i))
    subst j
    exact L.weight_parity_of_ne_two_scale S D _ _ u
      (h ▸ L.radicalNormGenerator_spec π D.uniformizer_irreducible i)
      (L.radicalWeightIdeal_eq π D.uniformizer_irreducible i) he

/-- The two primed ceilings compute the finite A-length at the modulus. -/
theorem radicalNormCongruenceQuotient_length_eq_formula (i : ℕ) :
    Module.length A (L.RadicalNormCongruenceQuotient D i) =
      (((((e + i) - ν' i) + 1) / 2 + (((e + i) - ω' i) + 1) / 2 : ℕ) : ℕ∞) := by
  have hI : Ideal.span {2 * π ^ i} = Ideal.span {π ^ (e + i)} := by
    rw [D.two_eq, mul_assoc, ← pow_add, Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit]
  letI : Finite (A ⧸ Ideal.span {2 * π ^ i}) := hI.symm ▸ D.quotient_finite (e + i)
  letI : Finite (L.RadicalNormCongruenceQuotient D i) :=
    Finite.of_equiv _ (L.radicalNormCongruenceEquiv D i).toEquiv.symm
  rw [← ENat.natCast_toNat (length_ne_top_of_finite (L.RadicalNormCongruenceQuotient D i))]
  apply ENat.natCast_inj.mpr
  have hq : 2 ≤ q := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  apply Nat.pow_right_injective hq
  dsimp only
  rw [← card_eq_card_residue_pow_length D (L.RadicalNormCongruenceQuotient D i),
    Nat.card_congr (L.radicalNormCongruenceEquiv D i).toEquiv,
    L.radicalNormResidue_range D i, hI, L.normGroup_quotient_card D _ _ _ _
      (L.radicalNormGenerator π D.uniformizer_irreducible i)
      (L.radicalNormGenerator_spec π D.uniformizer_irreducible i)
      (L.radicalNormGenerator_ne_zero π D.uniformizer_irreducible i)
      (L.radicalNormGenerator_valuation π D.uniformizer_irreducible i)
      (L.radicalWeightIdeal_eq π D.uniformizer_irreducible i)
      (L.radicalWeightExponent_bound D i)]
  congr 1
  have hνω := L.radicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  rcases L.radicalWeight_parity_or_above D i with h | h
  · rw [min_eq_right h]
    omega
  · by_cases hw : ω' i ≤ e + i
    · rw [min_eq_left hw]
      omega
    · rw [min_eq_right (by omega : e + i ≤ ω' i)]
      omega

/-- Additivity of the norm index along the pairing radical. -/
theorem normCongruenceIndex_eq_radical_length_add (i : ℕ) :
    L.normCongruenceIndex D i =
      Module.length A (L.RadicalNormCongruenceQuotient D i) +
        Module.length A ((L.pairingLattice π i) ⧸ (L.normLatticeIn D i ⊔ L.pairingRadicalIn D i)) := by
  have h := TauCeti.length_quotient_eq_length_map_add_length_quotient_sup
    (L.pairingRadicalIn D i) (L.normLatticeIn D i)
  rw [TauCeti.length_map_mkQ] at h
  exact h

end LocalDensityMass.BasedLattice
