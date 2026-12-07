import LocalDensityMass.LocalDensity.Odd.WeightedGramCongruenceDefects
import LocalDensityMass.LocalDensity.Basic.CountingSupport
import Mathlib.LinearAlgebra.Isomorphisms

/-! Scalar fibres of the weight maps on the congruence quotients. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd

variable {A : Type*} [CommRing A]

private def congruenceRingComplementaryPower (π : A) {r s : ℕ} (hs : s ≤ r) :
    CongruenceRing π s →ₗ[A] CongruenceRing π r := by
  let q : A →+* CongruenceRing π r := Ideal.Quotient.mk _
  let f : A →ₗ[A] CongruenceRing π r :=
    { toFun := fun a => q (π ^ (r - s) * a)
      map_add' := fun a b => by rw [mul_add, map_add]
      map_smul' := fun a b => by
        change q (π ^ (r - s) * (a * b)) = q a * q (π ^ (r - s) * b)
        rw [← map_mul]
        congr 1
        ring }
  refine Submodule.liftQ (Ideal.span {π ^ s}) f ?_
  intro a ha
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp ha
  change q (π ^ (r - s) * a) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact ⟨z, by rw [hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]⟩

private theorem congruenceRingComplementaryPower_mk (π : A) {r s : ℕ} (hs : s ≤ r) (a : A) :
    congruenceRingComplementaryPower π hs (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk (Ideal.span {π ^ r}) (π ^ (r - s) * a) := rfl

variable [IsDomain A]

/-- Multiplication by the complementary power gives a bijection from the
level-s quotient to the entire annihilator in the level-r quotient. -/
def congruenceRingPowAnnihilatorEquiv {π : A} (hπ : π ≠ 0)
    {r s : ℕ} (hs : s ≤ r) :
    CongruenceRing π s ≃ {x : CongruenceRing π r //
      (algebraMap A (CongruenceRing π r) π) ^ s * x = 0} := by
  let f (x : CongruenceRing π s) : {x : CongruenceRing π r //
      (algebraMap A (CongruenceRing π r) π) ^ s * x = 0} := by
    refine ⟨congruenceRingComplementaryPower π hs x, ?_⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (congruenceRing_pow_mul_eq_zero_iff hπ hs _).mpr
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [congruenceRingComplementaryPower_mk, map_mul, map_pow]
    rfl
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have he := congrArg Subtype.val h
    change congruenceRingComplementaryPower π hs (Ideal.Quotient.mk _ a) =
      congruenceRingComplementaryPower π hs (Ideal.Quotient.mk _ b) at he
    rw [congruenceRingComplementaryPower_mk, congruenceRingComplementaryPower_mk] at he
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨z, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (r-s) hπ)
    calc
      π ^ (r-s) * (a-b) = π ^ (r-s) * a - π ^ (r-s) * b := mul_sub _ _ _
      _ = π ^ r * z := hz
      _ = π ^ (r-s) * (π ^ s * z) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
  · intro x
    obtain ⟨y,hy⟩ := (congruenceRing_pow_mul_eq_zero_iff hπ hs x.val).mp x.property
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ a, Subtype.ext ?_⟩
    change congruenceRingComplementaryPower π hs (Ideal.Quotient.mk _ a) = x.val
    rw [congruenceRingComplementaryPower_mk, map_mul, map_pow]
    change (algebraMap A (CongruenceRing π r) π) ^ (r-s) * Ideal.Quotient.mk _ a = x.val
    rw [ha, ← hy]

/-- The bijection evaluates on each integral representative by
multiplication by the complementary power. -/
theorem congruenceRingPowAnnihilatorEquiv_mk {π : A} (hπ : π ≠ 0)
    {r s : ℕ} (hs : s ≤ r) (a : A) :
    (congruenceRingPowAnnihilatorEquiv hπ hs (Ideal.Quotient.mk _ a)).val =
      Ideal.Quotient.mk (Ideal.span {π ^ r}) (π ^ (r-s) * a) := rfl

/-- A specified preimage translates the annihilator to the scalar multiplication fibre. -/
def congruenceRingPowFibreEquiv {π : A} (hπ : π ≠ 0)
    {r s : ℕ} (hs : s ≤ r) (x₀ y : CongruenceRing π r)
    (hy : (algebraMap A (CongruenceRing π r) π) ^ s * x₀ = y) :
    CongruenceRing π s ≃ {x : CongruenceRing π r //
      (algebraMap A (CongruenceRing π r) π) ^ s * x = y} :=
  (congruenceRingPowAnnihilatorEquiv hπ hs).trans
    { toFun := fun x => ⟨x.val + x₀, by rw [mul_add, x.property, hy, zero_add]⟩
      invFun := fun x => ⟨x.val - x₀, by rw [mul_sub, x.property, hy, sub_self]⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }

variable [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]

/-- The full annihilator has the cardinality of the level-s quotient. -/
theorem congruenceRing_powAnnihilator_card {π : A} (hπ : Irreducible π)
    {r s : ℕ} (hs : s ≤ r) :
    Nat.card {x : CongruenceRing π r // (algebraMap A (CongruenceRing π r) π) ^ s * x = 0} =
      LocalDensityMass.Hanke.DVR.q A ^ s := by
  rw [← Nat.card_congr (congruenceRingPowAnnihilatorEquiv hπ.ne_zero hs)]
  exact LocalDensityMass.Hanke.DVR.card_quot_pow π hπ s

/-- Every attainable target of the literal multiplication map has the same
scalar fibre cardinality, including the zero and terminal exponents. -/
theorem congruenceRing_powFibre_card {π : A} (hπ : Irreducible π)
    {r s : ℕ} (hs : s ≤ r) (x₀ y : CongruenceRing π r)
    (hy : (algebraMap A (CongruenceRing π r) π) ^ s * x₀ = y) :
    Nat.card {x : CongruenceRing π r // (algebraMap A (CongruenceRing π r) π) ^ s * x = y} =
      LocalDensityMass.Hanke.DVR.q A ^ s := by
  rw [← Nat.card_congr (congruenceRingPowFibreEquiv hπ.ne_zero hs x₀ y hy)]
  exact LocalDensityMass.Hanke.DVR.card_quot_pow π hπ s

end LocalDensity.Odd
