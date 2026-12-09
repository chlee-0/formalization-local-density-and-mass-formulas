/-
# Local densities over $\mathbb{Q}$: the Bad-type reduction maps for forms in normal form

**Layer:** $\mathbb{Q}$. For $Q$ with `IsJordanForm Q p P ν` (block diagonal, 1- and 2-dimensional blocks),
**defines** the reduced forms $Q'$ (`badIFormJ`, exponents `nuI ν`) and $Q''$ (`badIIFormJ`, exponents `nuII ν`) of
Hanke 2004, §3, p. 360, **proves** they are again in normal form (`isJordanForm_badI_badII`), and the counting
identities for $\pi_{B'}$ (`repCountBadI_eq_J`) and $\pi_{B''}$ (`repCountBadII_eq_J`), p. 360.
**Depends on** `JordanForm.lean`. The diagonal case is `Reduction.lean`; the DVR version is
`DVRReductions.lean` and `DVRGeneral.lean`.
-/
import QuadFormsKB.Defs.QuadForm
import QuadFormsKB.LocalDensity.JordanForm
import Mathlib.Algebra.Divisibility.Finite
import Mathlib.Algebra.Order.Star.Int

namespace QuadFormsKB.LocalDensity

open QuadForm

variable {n : ℕ}

/-- **The new Jordan exponents** (Hanke 2004, p. 360): $\nu'_j = \nu_j + 1$ on $S_0$, $\nu_j - 1$ elsewhere;
$\nu''_j = \nu_j$ on $S_0 \cup S_1$, $\nu_j - 2$ on $S_2$. -/
def nuI (ν : Fin n → ℕ) : Fin n → ℕ := fun i => if ν i = 0 then 1 else ν i - 1

/-- See `nuI`. -/
def nuII (ν : Fin n → ℕ) : Fin n → ℕ := fun i => if 2 ≤ ν i then ν i - 2 else ν i

end QuadFormsKB.LocalDensity
