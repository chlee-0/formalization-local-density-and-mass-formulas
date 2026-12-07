import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The explicitly normalized trace character for the residual
the trace and Arf invariant calculation. The canonical prime-field algebra is local to this module. -/
noncomputable section
open scoped BigOperators
universe u
namespace LocalDensityMass.FiniteTrace
variable (k : Type u) [Field k] [Fintype k] [CharP k 2]
local instance : Algebra (ZMod 2) k := ZMod.algebra k 2

/-- Absolute trace is invariant under the square Frobenius. -/
theorem trace_square (x : k) :
    Algebra.trace (ZMod 2) k (x ^ 2) = Algebra.trace (ZMod 2) k x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) k) x
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using h

/-- Surjectivity includes even extension degrees, where trace of one can vanish. -/
theorem trace_surjective : Function.Surjective (Algebra.trace (ZMod 2) k) :=
  Algebra.trace_surjective (ZMod 2) k

/-- The fixed prime-field root is -1, not a chosen primitive root. -/
def character : AddChar k ℂ :=
  (AddChar.zmodChar 2 (by norm_num : (-1 : ℂ) ^ 2 = 1)).compAddMonoidHom
    (Algebra.trace (ZMod 2) k).toAddMonoidHom

/-- The literal complex sign of the absolute trace. -/
theorem character_apply (x : k) :
    character k x = (-1 : ℂ) ^ (Algebra.trace (ZMod 2) k x).val := rfl

/-- Square invariance at the same character and argument. -/
theorem character_square (x : k) : character k (x ^ 2) = character k x := by
  rw [character_apply, trace_square, character_apply]

/-- Nontriviality uses a trace-one preimage, not trace of one. -/
theorem character_ne_one : character k ≠ 1 := by
  obtain ⟨x, hx⟩ := trace_surjective k 1
  intro h
  have he := DFunLike.congr_fun h x
  rw [character_apply, hx] at he
  norm_num [ZMod.val_one_eq_one_mod] at he

local instance : DecidableEq k := Classical.decEq k

/-- Complete linear orthogonality for every coefficient, including zero. -/
theorem sum_character_mul (a : k) :
    ∑ x : k, character k (a * x) =
      if a = 0 then (Nat.card k : ℂ) else 0 := by
  classical
  simpa only [mul_comm, Nat.card_eq_fintype_card, apply_ite ((↑) : ℕ → ℂ), Nat.cast_zero] using
    AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one (character_ne_one k))

end LocalDensityMass.FiniteTrace
