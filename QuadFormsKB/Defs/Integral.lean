/-
# Integral quadratic forms

**Integrality means integrality of the upper-triangular coefficient matrix.** An integral
quadratic form in `n` variables is an integer quadratic polynomial
`Q(x) = ∑_{i ≤ j} c i j * x i * x j` (`IntQF n := QuadForm ℤ n`, see `Defs/QuadForm.lean`),
and a rational form is integral (`RatQF.IsIntegral`) when all its coefficients `c i j` are
integers, equivalently when it takes integer values on `ℤⁿ` (the sense of the 290-Theorem).

*Secondary notion.* Some literature (O'Meara's *integral*, the 15-Theorem) uses the stricter
**classically integral**: `Q(x) = xᵀ A x` for a symmetric integer Gram matrix `A`,
equivalently every cross coefficient is even (`Equiv/Integral.lean`). It is kept only for
statements that need it.

The link to Mathlib's `QuadraticForm ℤ (Fin n → ℤ)` is the bijection in `Equiv/Mathlib.lean`.
-/
import Mathlib.NumberTheory.Padics.PadicNumbers
import QuadFormsKB.Defs.QuadForm

open Matrix

namespace QuadFormsKB

variable {n : ℕ}

/-- An integral quadratic form: an integer quadratic polynomial `∑_{i ≤ j} c i j x i x j`. -/
abbrev IntQF (n : ℕ) := QuadForm ℤ n

end QuadFormsKB
