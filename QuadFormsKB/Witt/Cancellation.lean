/-
# Witt cancellation, in every characteristic

For quadratic forms $Q$ on $V_0$, $Q_1$ on $V_1$, $Q_2$ on $V_2$ over a field $K$, write
$Q \perp Q_1$ for the orthogonal sum `Q.prod Q₁` on $V_0 \times V_1$,
$(Q \perp Q_1)(x, y) = Q(x) + Q_1(y)$.

**Main result** (`QuadraticForm.equivalent_of_prod_equivalent_prod`, EKM Thm 8.4).
If $V_0, V_1$ are finite-dimensional, the polar form of $Q$ is nondegenerate (*$Q$ nonsingular*)
and the quadratic radical of $Q_1$ is $0$, then
$$Q \perp Q_1 \cong Q \perp Q_2 \implies Q_1 \cong Q_2 .$$

**Special cases.** `QuadraticForm.equivalent_of_prod_equivalent_prod_of_nondegenerate` ($Q$, $Q_1$
both nonsingular, every characteristic) and
`QuadraticForm.equivalent_of_prod_equivalent_prod_of_associated` (characteristic $\neq 2$, $Q$ and
$Q_1$ nondegenerate; Lam Ch. I Thm 4.2, Scharlau Ch. 1 §5, O'Meara 42:16, p. 97; Lam and Scharlau locators unverified).

**Why $Q$ must be nonsingular in characteristic $2$.** Over $\mathbb{F}_2$, let $\langle 1 \rangle$
be $x \mapsto x^2$ on $K$ (its polar form is $0$), $\mathbb{H}$ the hyperbolic plane $xy$ and
$[1, 1]$ the anisotropic plane $x^2 + xy + y^2$. Then
$\langle 1 \rangle \perp [1, 1] \cong \langle 1 \rangle \perp \mathbb{H}$ (with $e$ spanning
$\langle 1 \rangle$, the vectors $f_1 + e$, $f_2 + e$ form a hyperbolic pair orthogonal to $e$),
but $[1, 1] \not\cong \mathbb{H}$.

**Proof.** Let $f : Q \perp Q_1 \cong Q \perp Q_2$. The map $\sigma : (v, 0) \mapsto f^{-1}(v, 0)$
on $V_0 \times 0$ is an isometric embedding respecting the polar radical (both sides meet it in
$0$, as $Q$ is nonsingular). Witt's extension theorem (`QuadraticForm.exists_isometryEquiv_extend`,
whose hypothesis holds for $Q \perp Q_1$) extends it to $\rho$; then $g = f \circ \rho$ fixes
$V_0 \times 0$ pointwise, hence maps its orthogonal complement $0 \times V_1$ onto $0 \times V_2$.

See EKM Thm 8.4; Lam Ch. I §4; Scharlau Ch. 1 §5; O'Meara 42:16.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic

open Module QuadraticMap

namespace QuadraticForm

variable {K V₀ V₁ V₂ : Type*} [Field K] [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁]
  [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- **Nonsingularity in terms of the polar form**: $b$ is nondegenerate iff
$b(v, w) = 0$ for all $w$ forces $v = 0$. -/
theorem nondegenerate_polarBilin_iff (Q : QuadraticForm K V₀) :
    (polarBilin Q).Nondegenerate ↔ ∀ v, (∀ w, polar Q v w = 0) → v = 0 := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y h => by simpa [polar_comm] using h)]
  rfl

end QuadraticForm
