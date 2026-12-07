/-
# The local Hilbert symbol over $\mathbb{Q}_p$ (Serre, *A Course in Arithmetic*, II–III)

The steps toward Hilbert reciprocity $\prod_v (a,b)_v = 1$ (`hilbert_product_formula`).
Every element of $\mathbb{Q}_p^\times$ is $p^k u$ with $k \in \mathbb{Z}$ and $u$ a
$p$-adic unit, so everything is stated for such products.

* squares in $\mathbb{Q}_p$: for $p$ odd via the residue of $u$ in $\mathbb{F}_p$; for
  $p = 2$ via $u \bmod 8$;
* $(u, v)_p = 1$ for units, $p$ odd;
* the explicit formulas for $(a,b)_p$: $p$ odd and $p = 2$;
* $(a,b)_p = 1$ for almost all $p$.


-/
import QuadFormsKB.Defs.Hilbert
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.SimpleRing.Principal

namespace QuadFormsKB.HilbertLocal

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Squares in $\mathbb{Q}_p$, $p$ odd -/

/-! ### Squares in $\mathbb{Q}_2$ -/

/-! ### Units, $p$ odd -/

/-! ### The explicit formula, $p$ odd -/

/-! ### The explicit formula, $p = 2$ -/

/-! ### Almost all places -/

/-! ### Bimultiplicativity -/

/-- **Bimultiplicativity over $\mathbb{R}$:** for nonzero $a, a', b \in \mathbb{R}$,
$(a a', b)_{\mathbb{R}} = (a, b)_{\mathbb{R}}\, (a', b)_{\mathbb{R}}$ (from `hilbertSymbol_real`). -/
@[kb "serre1973" "Ch. III §1.2, Thm. 2 [unverified]"]
theorem hilbertSymbol_real_mul_left (a a' b : ℝ) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) :
    hilbertSymbol ℝ (a * a') b = hilbertSymbol ℝ a b * hilbertSymbol ℝ a' b := by
  have hpos : ∀ x y : ℝ, (0 < x ∨ 0 < y) → hilbertSymbol ℝ x y = 1 := by
    intro x y h
    unfold hilbertSymbol
    rw [if_pos]
    rcases h with h | h
    · refine ⟨1, 0, Real.sqrt x, by simp [Prod.ext_iff], ?_⟩
      rw [Real.sq_sqrt h.le]; ring
    · refine ⟨0, 1, Real.sqrt y, by simp [Prod.ext_iff], ?_⟩
      rw [Real.sq_sqrt h.le]; ring
  have hneg : ∀ x y : ℝ, x < 0 → y < 0 → hilbertSymbol ℝ x y = -1 := by
    intro x y hx hy
    unfold hilbertSymbol
    rw [if_neg]
    rintro ⟨X, Y, Z, hne, h⟩
    apply hne
    have hX : X = 0 := by
      by_contra hX
      have : 0 < X ^ 2 := by positivity
      nlinarith [sq_nonneg Y, sq_nonneg Z]
    have hY : Y = 0 := by
      by_contra hY
      have : 0 < Y ^ 2 := by positivity
      nlinarith [sq_nonneg X, sq_nonneg Z]
    have hZ : Z = 0 := by
      subst hX hY
      simpa using h
    simp [hX, hY, hZ]
  have e : ∀ x : ℝ, x ≠ 0 → hilbertSymbol ℝ x b = if x < 0 ∧ b < 0 then -1 else 1 := by
    intro x hx
    split_ifs with hc
    · exact hneg x b hc.1 hc.2
    · apply hpos
      rcases lt_or_gt_of_ne hx with h1 | h1
      · rcases lt_or_gt_of_ne hb with h2 | h2
        · exact absurd ⟨h1, h2⟩ hc
        · exact Or.inr h2
      · exact Or.inl h1
  rw [e _ (mul_ne_zero ha ha'), e _ ha, e _ ha']
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne ha' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hb with h3 | h3
  all_goals
    first
    | (have : 0 < a * a' := by nlinarith
       simp [h1, h2, h3, not_lt.mpr this.le, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le])
    | (have : a * a' < 0 := by nlinarith
       simp [h1, h2, h3, this, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le])

end QuadFormsKB.HilbertLocal
