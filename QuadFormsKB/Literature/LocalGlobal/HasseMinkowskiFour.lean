/-
# Hasse–Minkowski for quaternary forms: the blueprint

Serre, *A Course in Arithmetic*, IV §3.2, case $n = 4$. For
$f = \langle a_1, a_2, -a_3, -a_4 \rangle$ ($a_i \in \mathbb{Q}^\times$):

1. a binary form $\langle a, b \rangle$ represents $x \ne 0$ over a field $K$ iff
   $(x, -ab)_K = (a, b)_K$;
2. if $f$ is isotropic over $\mathbb{Q}_v$, some $x_v \ne 0$ is represented by both $\langle a_1, a_2 \rangle$
   and $\langle a_3, a_4 \rangle$ over $\mathbb{Q}_v$;
3. prescribed local symbols glue the $x_v$ into one rational $x$;
4. by $n = 3$, both binary forms represent $x$ over $\mathbb{Q}$, so $f$ is isotropic over $\mathbb{Q}$.


-/
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.CompletePartialOrder
import QuadFormsKB.Equiv.Hilbert

namespace QuadFormsKB.HM4

/-- **Binary forms and the Hilbert symbol** (valid over every field): over a field
$K \supseteq \mathbb{Q}$, for nonzero $a, b, x$, the form $a X^2 + b Y^2$ takes the value $x$ for some
$X, Y \in K$ iff $\left(\tfrac{a}{x}, \tfrac{b}{x}\right)_K = 1$ (i.e. $\langle -x, a, b \rangle$ is
isotropic).

*Caution.* The often-quoted form "$(x, -ab)_K = (a, b)_K$" needs bimultiplicativity of the
symbol, which holds over $\mathbb{Q}_p$ and $\mathbb{R}$ but **not** over $\mathbb{Q}$: for $a = b = -1$,
$x = 3$ it gives $-1 = -1$ although $-X^2 - Y^2 = 3$ has no rational solution (this counterexample
was found by computer search). -/
@[kb "serre1973" "Ch. IV §2.2, Thm. 6 (n = 2) [unverified]"]
theorem binary_represents_iff (K : Type*) [Field K] [NeZero (2 : K)] (a b x : K) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : x ≠ 0) :
    (∃ X Y : K, a * X ^ 2 + b * Y ^ 2 = x) ↔ hilbertSymbol K (a / x) (b / x) = 1 := by
  rw [hilbertSymbol_eq_one_iff_conic K two_ne_zero (div_ne_zero ha hx) (div_ne_zero hb hx)]
  have key : ∀ X Y : K, a / x * X ^ 2 + b / x * Y ^ 2 = (a * X ^ 2 + b * Y ^ 2) / x := by
    intro X Y; ring
  constructor
  · rintro ⟨X, Y, h⟩
    refine ⟨X, Y, ?_⟩
    rw [key, h, div_self hx]
  · rintro ⟨X, Y, h⟩
    refine ⟨X, Y, ?_⟩
    rw [key, div_eq_one_iff_eq hx] at h
    exact h

end QuadFormsKB.HM4
