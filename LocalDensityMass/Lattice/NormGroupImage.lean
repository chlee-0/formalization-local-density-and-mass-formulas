import LocalDensityMass.Invariants.NormCongruenceIndex
import LocalDensityMass.Lattice.LatticeIdeals
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The additive norm-image identification preceding the order formula in
the manuscript. It uses the canonical quotient and its
quadratic value map. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer

/-- The scale of the pairing lattice lies in the indicated ideal. -/
theorem scaleIdeal_pairingLattice_le (i : ℕ) :
    L.scaleIdeal (L.pairingLattice π i) ≤ Ideal.span {π ^ i} := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact Ideal.mem_span_singleton.mpr (x.property y.val)

/-- The quadratic value becomes additive modulo the `2π^i` ideal. -/
def normResidue (i : ℕ) :
    L.pairingLattice π i →+ A ⧸ Ideal.span {2 * π ^ i} where
  toFun x := Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x)
  map_zero' := by simp
  map_add' := by
    intro x y
    apply sub_eq_zero.mp
    rw [← map_add, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    have hp := L.Q_polar x.val y.val
    dsimp [QuadraticMap.polar] at hp
    have he : L.Q (x.val + y.val) - (L.Q x.val + L.Q y.val) =
        2 * L.h x.val y.val := by linear_combination hp
    change 2 * π ^ i ∣ L.Q (x.val + y.val) - (L.Q x.val + L.Q y.val)
    rw [he]
    exact mul_dvd_mul_left 2 (x.property y.val)

theorem normResidue_apply (i : ℕ) (x : L.pairingLattice π i) :
    L.normResidue D i x = Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x) :=
  rfl

/-- The kernel is the norm lattice inside the pairing lattice. -/
theorem normResidue_ker (i : ℕ) :
    (L.normResidue D i).ker = (L.normLatticeIn D i).toAddSubgroup := by
  ext x
  change Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x) = 0 ↔
    x ∈ L.normLatticeIn D i
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    L.mem_normLatticeIn]

private theorem two_scale_residue_zero (i : ℕ) {b : A}
    (hb : b ∈ L.scaleIdeal (L.pairingLattice π i)) :
    Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (2 * b) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact mul_dvd_mul_left 2
    (Ideal.mem_span_singleton.mp (L.scaleIdeal_pairingLattice_le D i hb))

/-- Adding twice the scale ideal does not change the residue image. -/
theorem normResidue_range (i : ℕ) :
    (L.normResidue D i).range = (L.normGroup (L.pairingLattice π i)).map
      (Ideal.Quotient.mk (Ideal.span {2 * π ^ i})).toAddMonoidHom := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨L.Q x, ?_, rfl⟩
    exact (L.mem_normGroup_iff _ _).mpr ⟨x, 0, by simp, by simp⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, c, hc, rfl⟩ := (L.mem_normGroup_iff _ _).mp hb
    refine ⟨x, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x) =
      Ideal.Quotient.mk (Ideal.span {2 * π ^ i}) (L.Q x + 2 * c)
    rw [map_add, L.two_scale_residue_zero D i hc, add_zero]

/-- The author's isomorphism of additive groups for the `A_i/B_i`. -/
def normCongruenceEquiv (i : ℕ) :
    L.NormCongruenceQuotient D i ≃+ (L.normResidue D i).range := by
  change ((L.pairingLattice π i) ⧸ (L.normLatticeIn D i).toAddSubgroup) ≃+
    (L.normResidue D i).range
  exact (QuotientAddGroup.quotientAddEquivOfEq (L.normResidue_ker D i).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (L.normResidue D i))

theorem normCongruenceEquiv_mk (i : ℕ) (x : L.pairingLattice π i) :
    (L.normCongruenceEquiv D i (Submodule.Quotient.mk x) :
      A ⧸ Ideal.span {2 * π ^ i}) = L.normResidue D i x := by
  change ((QuotientAddGroup.quotientKerEquivRange (L.normResidue D i)
    (QuotientAddGroup.quotientAddEquivOfEq (L.normResidue_ker D i).symm
      (QuotientAddGroup.mk x))) : A ⧸ Ideal.span {2 * π ^ i}) = _
  rw [QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

theorem normCongruenceQuotient_card_eq (i : ℕ) :
    Nat.card (L.NormCongruenceQuotient D i) = Nat.card ((L.normResidue D i).range) :=
  Nat.card_congr (L.normCongruenceEquiv D i).toEquiv

end LocalDensityMass.BasedLattice
