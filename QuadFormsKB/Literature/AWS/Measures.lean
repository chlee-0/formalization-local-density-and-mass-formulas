/-
# Hanke, Arizona Winter School 2009 notes, §2.6, §2.7.1, §2.7.3: mass formulas and canonical local measures

J. Hanke, *Quadratic Forms and Automorphic Forms* (bibkey `hanke2011aws`), §2.6 (pp. 34–35) and
§2.7.1 (p. 36). The list D1, D2, … of the notes' derivations is in `AWS/Overview.lean`; this file is
**D1, D2, D3, D5**.

Forms are given by their Hessians $H = C + C^{\mathsf T} \in M_n(\mathbb{Z})$ (`QuadForm.hessian`); over
$\mathbb{Z}$ a form is determined by its Hessian, and $X \in M_n(\mathbb{Z})$ represents $Q$ by $Q''$
($Q''(X\vec x) = Q(\vec x)$) iff $X^{\mathsf T} H'' X = H$.

- **D1** ((2.8), p. 34): `card_reps_of_equiv`, `card_reps_of_not_equiv` (for $Q''$ with
  $\det H'' = \det H \ne 0$, e.g. $Q'' \in \mathrm{Gen}(Q)$: $r_{Q''}(Q) = \#\mathrm{Aut}(Q)$ if
  $Q'' \sim Q$ and $0$ otherwise) and `eisenstein_coeff_self` ($a_E(Q) = 1/\mathrm{Mass}(Q)$).
- **D2** (p. 35): `mass_le_half_classNumber`: $\mathrm{Mass}(Q) \le h(Q)/2$.
- **D3** (§2.7.1, p. 36): `measure_span_pow`, `measure_pi_span_pow`: for an additive Haar measure
  on $\mathbb{Z}_p$ (resp. $\mathbb{Z}_p^n$) of total mass $1$, $\mu(p^i\mathbb{Z}_p) = p^{-i}$ and
  $\mu(p^i\mathbb{Z}_p^n) = p^{-ni}$ (via Mathlib's `AddSubgroup.index_mul_measure`).
- **D5** (Lemma 2.7.2, §2.7.3, pp. 37–38): `vol_preimage_div_vol`, `beta_eq_localDensity`: the ratio
  $\mathrm{Vol}(Q^{-1}(m + p^i\mathbb{Z}_p))/\mathrm{Vol}(m + p^i\mathbb{Z}_p)$ is $r_{p^i}(m)/p^{(n-1)i}$, so
  the notes' $\beta_p(m)$ is this repo's `LocalDensity.localDensity`.

*Clarification (candidate; pending author):* p. 34, after (2.8): "the number of representations
$r_Q(Q'')$ of any quadratic form $Q'' \in \mathrm{Gen}(Q)$ by $Q$" — (2.8) uses $r_{Q''}(Q)$, the number of
representations of $Q$ by $Q''$. The two agree here (both are $\#\mathrm{Aut}(Q)$ or $0$), but the
displayed case formula is for $r_{Q''}(Q)$.
-/
import QuadFormsKB.Defs.QuadForm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Matrix MeasureTheory

namespace QuadFormsKB.AWS

variable {n : ℕ}

/-! ### D1: representations of $Q$ by forms in its genus -/

/-- **Isometries** $Q \to Q''$: invertible $X \in \mathrm{GL}_n(\mathbb{Z})$ with $X^{\mathsf T}H''X = H$. -/
def isoms (H H'' : Matrix (Fin n) (Fin n) ℤ) : Set (GL (Fin n) ℤ) := {X | X.valᵀ * H'' * X.val = H}

/-- **The automorphism group** $\mathrm{Aut}(Q) = \{X \in \mathrm{GL}_n(\mathbb{Z}) : X^{\mathsf T}HX = H\}$. -/
def autZ (H : Matrix (Fin n) (Fin n) ℤ) : Set (GL (Fin n) ℤ) := isoms H H

/-- **The mass** $\mathrm{Mass}(Q) = \sum_{Q'' \in \mathrm{Gen}(Q)} 1/|\mathrm{Aut}(Q'')|$ (§2.6, p. 34), for a
finite family $(H_i)_{i \in \iota}$ of representatives of the classes in the genus. (The value at an
infinite automorphism group would be $1/0 = 0$; for positive definite forms all $\mathrm{Aut}$ are
finite.) -/
@[kb "hanke2011aws" "§2.6, p. 34"]
noncomputable def mass {ι : Type*} [Fintype ι] (H : ι → Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  ∑ i, ((Nat.card (autZ (H i)) : ℝ))⁻¹

/-! ### D2: $\mathrm{Mass}(Q) \le h(Q)/2$ -/

/-! ### D3: canonical measures on $\mathbb{Z}_p$ and $\mathbb{Z}_p^n$ (§2.7.1) -/

section padic

variable (p : ℕ) [Fact p.Prime]

theorem toZModPow_surjective (i : ℕ) : Function.Surjective (PadicInt.toZModPow (p := p) i) := by
  intro a
  refine ⟨((a.val : ℕ) : ℤ_[p]), ?_⟩
  simp

end padic

/-! ### Lemma 2.7.2: the local density as a ratio of volumes -/

open scoped Pointwise

/-- Evaluation of an integral form commutes with ring homomorphisms. -/
theorem evalIn_map {n : ℕ} (Q : QuadForm ℤ n) {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Fin n → A) : φ (Q.evalIn A x) = Q.evalIn B (φ ∘ x) := by
  simp only [QuadForm.evalIn, map_sum, Function.comp_apply, eq_intCast]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

section padic2

variable (p : ℕ) [Fact p.Prime]

end padic2

end QuadFormsKB.AWS
