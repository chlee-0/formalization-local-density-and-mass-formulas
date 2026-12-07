import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
The numerical expression in `thm:local-density-invariants`.
These records are NOT yet lattices, canonical quotient spaces or a semantic
local density. Connecting them to the manuscript is a separate proof task.
-/

open scoped BigOperators

namespace LocalDensityMass

def pFactor (q a : ℕ) : ℚ :=
  ∏ j ∈ Finset.range a, (1 - (q : ℚ) ^ (-((2 * (j + 1) : ℕ) : ℤ)))

inductive SplitType
  | split
  | nonsplit
  deriving DecidableEq

def SplitType.sign : SplitType → ℚ
  | .split => 1
  | .nonsplit => -1

structure EvenFactor where
  halfDimension : ℕ
  halfDimension_pos : 0 < halfDimension
  splitType : SplitType

structure FormulaData where
  q : ℕ
  q_at_least_two : 2 ≤ q
  volumeExponent : ℤ
  componentExponent : ℕ
  evenFactors : List EvenFactor
  oddHalfDimensions : List ℕ

def closedFactor (D : FormulaData) : ℚ :=
  (2 : ℚ) ^ ((D.componentExponent : ℤ) + (D.evenFactors.length : ℤ) - 1) *
  (D.q : ℚ) ^ D.volumeExponent *
  (D.evenFactors.map fun f =>
    (1 - f.splitType.sign * (D.q : ℚ) ^ (-(f.halfDimension : ℤ))) *
      pFactor D.q (f.halfDimension - 1)).prod *
  (D.oddHalfDimensions.map fun r => pFactor D.q r).prod

@[simp] theorem pFactor_zero (q : ℕ) : pFactor q 0 = 1 := by
  simp [pFactor]

def numericalEmptyFixture : FormulaData where
  q := 2
  q_at_least_two := by decide
  volumeExponent := 0
  componentExponent := 0
  evenFactors := []
  oddHalfDimensions := []

/-- A boundary test for the INTEGER exponent β+c-1, not a rank-zero density theorem. -/
theorem numericalEmptyFixture_factor : closedFactor numericalEmptyFixture = (1 / 2 : ℚ) := by
  norm_num [closedFactor, numericalEmptyFixture]

end LocalDensityMass
