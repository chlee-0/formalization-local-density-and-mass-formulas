import LocalDensityMass.Invariants.GaussBinarySign
import LocalDensityMass.Foundations.OrthogonalGroups.FiniteTraceBinaryPlane

/-!
In Lemma 7.6 (`lem:gauss-binary-sign`), the two averages use the shared
zero-minus-one fibre difference to pass to the canonical absolute-trace
character. The higher-level clauses use
`BasedLattice.gaussSum_hyperbolicPlane_of_lt` and
`BasedLattice.gaussSum_twistedPlane_of_lt`.
-/

noncomputable section
open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]

local notation "q" => Nat.card κ

private theorem sum_trace_split :
    ∑ v : κ × κ, FiniteTrace.character κ (v.1 * v.2) = (q : ℂ) := by
  rw [Fintype.sum_prod_type]
  simpa only [one_mul, zero_mul, zero_add, add_zero, AddChar.map_zero_eq_one, mul_one] using
    FiniteTrace.sum_binary_of_ne_zero κ 0 0 1 one_ne_zero

local instance gaussBinarySignPrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

private theorem sum_trace_twist (t : κ) (ht : Algebra.trace (ZMod 2) κ t = 1) :
    ∑ v : κ × κ, FiniteTrace.character κ (v.1 * v.2 + t * (v.1 + v.2) ^ 2) =
      -(q : ℂ) := by
  have hphase : FiniteTrace.character κ (t * t) = -1 := by
    rw [FiniteTrace.character_apply, ← pow_two, FiniteTrace.trace_square, ht]
    norm_num [ZMod.val_one_eq_one_mod]
  have hform (a b : κ) :
      a * b + t * (a + b) ^ 2 = t * a ^ 2 + a * b + t * b ^ 2 := by
    rw [CharTwo.add_sq]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hform]
  simpa only [one_mul, hphase, mul_neg_one] using
    FiniteTrace.sum_binary_of_ne_zero κ t t 1 one_ne_zero

variable (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation:max "R" m:arg => CongruenceRing π m

/-- The level-`j` split-plane average evaluated at the canonical trace character. -/
theorem gaussSum_hyperbolicPlane (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ)
    (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (hyperbolicPlane (F := F) D j).gaussSum D (e + j + 1) χ = (q : ℂ)⁻¹ := by
  have hcanonical := sum_binaryResidue_eq_fiberDifference (fun v : κ × κ => v.1 * v.2)
    (fun s a b => by ring) (FiniteTrace.character κ) (FiniteTrace.character_ne_one κ)
  rw [gaussSum_hyperbolicPlane_eq_fiberDifference D j χ hχ, ← hcanonical, sum_trace_split]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  field_simp [hq] <;> ring

/-- The level-`j` nonsplit-plane average evaluated at the canonical trace character. -/
theorem gaussSum_twistedPlane (j : ℕ) (τ : A)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1)
    (χ : AddChar (R (e + j + 1)) ℂ) (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (twistedPlane (F := F) D j τ).gaussSum D (e + j + 1) χ = -(q : ℂ)⁻¹ := by
  have hcanonical := sum_binaryResidue_eq_fiberDifference
    (fun v : κ × κ => v.1 * v.2 + D.reduction τ * (v.1 + v.2) ^ 2)
    (fun s a b => by
      dsimp only
      ring)
    (FiniteTrace.character κ) (FiniteTrace.character_ne_one κ)
  -- The trace-one obstruction makes the twisted zero fibre a singleton.
  have hzero := card_twistedResidue_zero (D.reduction τ) hτ
  rw [hzero] at hcanonical
  rw [gaussSum_twistedPlane_eq_fiberDifference D j τ χ hχ, hzero, ← hcanonical,
    sum_trace_twist _ hτ]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  field_simp [hq] <;> ring

end LocalDensityMass.Manuscript.Section07
