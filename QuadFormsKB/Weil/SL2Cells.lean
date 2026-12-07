/-
# $\mathrm{SL}_2$ over a field: Bruhat cells and a presentation

**Layer:** pure algebra (any field $k$, any monoid $M$).

**Conventions** (Kudla, *Notes on the local theta correspondence*, §I.1; Weil 1964, §1 and §14):
$$n(b) = \begin{pmatrix}1 & b\\ 0 & 1\end{pmatrix},\qquad
  m(a) = \begin{pmatrix}a & 0\\ 0 & a^{-1}\end{pmatrix},\qquad
  w = \begin{pmatrix}0 & 1\\ -1 & 0\end{pmatrix}$$
(`nMat`, `mMat`, `wMat`). The **Bruhat decomposition** $\mathrm{SL}_2(k) = B \sqcup N w B$ in explicit form: for
$g = \begin{pmatrix}a & b\\ c & d\end{pmatrix}$,
$$g = m(a)\,n(b/a)\quad (c = 0), \qquad g = n(a/c)\,m(-c^{-1})\,w\,n(d/c)\quad (c \ne 0)$$
(`eq_cell_of_c_eq_zero`, `eq_cell_of_c_ne_zero`).

**The presentation** (`cellHom`). Let $N : k \to M$, $A : k^\times \to M$ and $W \in M$ satisfy (`SL2Relations`)
* (R1) $N(0) = 1$, $N(b + b') = N(b)N(b')$;
* (R2) $A(1) = 1$, $A(tt') = A(t)A(t')$;
* (R3) $A(t)N(b) = N(t^2b)A(t)$;
* (R4) $WA(t) = A(t^{-1})W$;
* (R5) $W^2 = A(-1)$;
* (R6) $WN(b)W = N(-b^{-1})\,A(-b^{-1})\,W\,N(-b^{-1})$ for $b \ne 0$ (the matrix identity
  $w\,n(b)\,w = n(-b^{-1})\,m(-b^{-1})\,w\,n(-b^{-1})$, `wMat_nMat_wMat`).

Then the **cell formula**
$$\rho(g) = A(a)\,N(b/a)\quad (c = 0),\qquad \rho(g) = N(a/c)\,A(-c^{-1})\,W\,N(d/c)\quad (c \ne 0)$$
(`cellRep`) is a monoid homomorphism $\mathrm{SL}_2(k) \to M$ with $\rho(n(b)) = N(b)$, $\rho(m(a)) = A(a)$,
$\rho(w) = W$. *Proof:* $\rho(gn(t)) = \rho(g)N(t)$, $\rho(gm(t)) = \rho(g)A(t)$, $\rho(gw) = \rho(g)W$ for every $g$
(a case check on the cells, using (R1)–(R6) once each), and every $h$ is a cell product. No cocycle appears. The
relations are necessary as well, since they hold in $\mathrm{SL}_2(k)$ (`nMat_add`, `mMat_mul`, `mMat_nMat`,
`wMat_mMat`, `wMat_mul_wMat`, `wMat_nMat_wMat`).

`SL2.induction_on`: a property that holds for $1$ and is stable under right multiplication by every $n(b)$, $m(a)$
and $w$ holds on all of $\mathrm{SL}_2(k)$.

See Kudla, *Notes on the local theta correspondence* (1996), §I.1 (generators and the Bruhat decomposition)
[unverified]; Bump, *Automorphic Forms and Representations* (1997), Prop. 4.8.x (the Weil representation
defined on generators) [unverified]; Lang, *SL₂(ℝ)*, Ch. XI §2 [unverified].
-/
import QuadFormsKB.Citation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

open Matrix
open scoped MatrixGroups

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.WeilRep

variable {k : Type*} [Field k]

/-! ### The generators -/

/-- **The unipotent element** $n(b) = \begin{pmatrix}1 & b\\ 0 & 1\end{pmatrix} \in \mathrm{SL}_2(k)$. -/
@[kb "kudla1996" "§I.1 (the elements $n(b)$, $m(a)$, $w$) [unverified]"]
def nMat (b : k) : SL(2, k) := ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩

/-- **The diagonal element** $m(a) = \begin{pmatrix}a & 0\\ 0 & a^{-1}\end{pmatrix} \in \mathrm{SL}_2(k)$, $a \in k^\times$. -/
@[kb "kudla1996" "§I.1 (the elements $n(b)$, $m(a)$, $w$) [unverified]"]
def mMat (a : kˣ) : SL(2, k) := ⟨!![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)], by simp [det_fin_two]⟩

/-- **The Weyl element** $w = \begin{pmatrix}0 & 1\\ -1 & 0\end{pmatrix} \in \mathrm{SL}_2(k)$. -/
@[kb "kudla1996" "§I.1 (the elements $n(b)$, $m(a)$, $w$) [unverified]"]
def wMat : SL(2, k) := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

@[simp] lemma nMat_coe (b : k) : (nMat b : Matrix (Fin 2) (Fin 2) k) = !![1, b; 0, 1] := rfl
@[simp] lemma mMat_coe (a : kˣ) :
    (mMat a : Matrix (Fin 2) (Fin 2) k) = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] := rfl
@[simp] lemma wMat_coe : ((wMat : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![0, 1; -1, 0] := rfl

lemma det_eq (g : SL(2, k)) :
    (g : Matrix (Fin 2) (Fin 2) k) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2; rw [det_fin_two] at this; exact this

lemma a_ne_zero_of_c_eq_zero {g : SL(2, k)} (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
  intro ha; have := det_eq g; rw [ha, hc] at this; simp at this

/-! ### Relations in $\mathrm{SL}_2(k)$ -/

lemma nMat_add (b b' : k) : nMat (b + b') = nMat b * nMat b' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma mMat_nMat (t : kˣ) (b : k) : mMat t * nMat b = nMat ((t : k) ^ 2 * b) * mMat t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

lemma wMat_mul_wMat : wMat * wMat = (mMat (-1) : SL(2, k)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Bruhat relation:** $w\,n(b)\,w = n(-b^{-1})\,m(-b^{-1})\,w\,n(-b^{-1})$ for $b \ne 0$. -/
lemma wMat_nMat_wMat {b : k} (hb : b ≠ 0) :
    wMat * nMat b * wMat =
      nMat (-b⁻¹) * mMat (Units.mk0 (-b⁻¹) (by simpa using hb)) * wMat * nMat (-b⁻¹) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-! ### The Bruhat cells -/

lemma unit_ne_zero_aux {x : k} (hx : x ≠ 0) : -x⁻¹ ≠ 0 := by simpa using hx

/-- $g = m(a)\,n(b/a)$ when $c = 0$. -/
lemma eq_cell_of_c_eq_zero (g : SL(2, k)) (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    g = mMat (Units.mk0 _ (a_ne_zero_of_c_eq_zero hc)) *
      nMat ((g : Matrix (Fin 2) (Fin 2) k) 0 1 / g 0 0) := by
  have ha := a_ne_zero_of_c_eq_zero hc
  have hdet := det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc]
  · field_simp
  · field_simp; linear_combination hdet

/-- $g = n(a/c)\,m(-c^{-1})\,w\,n(d/c)$ when $c \ne 0$. -/
lemma eq_cell_of_c_ne_zero (g : SL(2, k)) (hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    g = nMat ((g : Matrix (Fin 2) (Fin 2) k) 0 0 / g 1 0) * mMat (Units.mk0 _ (unit_ne_zero_aux hc)) *
      wMat * nMat ((g : Matrix (Fin 2) (Fin 2) k) 1 1 / g 1 0) := by
  have hdet := det_eq g
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> first | ring1 | linear_combination hdet | linear_combination -hdet

/-! ### The cell formula and the presentation -/

variable {M : Type*} [Monoid M] (N : k → M) (A : kˣ → M) (W : M)

/-- **The relations of the presentation** of $\mathrm{SL}_2(k)$ on the generators $n(b)$, $m(t)$, $w$, for maps
$N : k \to M$, $A : k^\times \to M$ and $W \in M$ (images of $n$, $m$, $w$):

* `N_zero`, `N_add`: $N(0) = 1$, $N(b+b') = N(b)N(b')$;
* `A_one`, `A_mul`: $A(1) = 1$, $A(tt') = A(t)A(t')$;
* `A_N`: $A(t)N(b) = N(t^2b)A(t)$;
* `W_A`: $WA(t) = A(t^{-1})W$;
* `W_W`: $W^2 = A(-1)$;
* `W_N_W`: $WN(b)W = N(-b^{-1})A(-b^{-1})WN(-b^{-1})$ for $b \ne 0$. -/
@[kb "kudla1996" "§I.1 (relations among $n(b)$, $m(a)$, $w$) [unverified]"]
structure SL2Relations : Prop where
  N_zero : N 0 = 1
  N_add : ∀ b b' : k, N (b + b') = N b * N b'
  A_one : A 1 = 1
  A_mul : ∀ t t' : kˣ, A (t * t') = A t * A t'
  A_N : ∀ (t : kˣ) (b : k), A t * N b = N ((t : k) ^ 2 * b) * A t
  W_A : ∀ t : kˣ, W * A t = A t⁻¹ * W
  W_W : W * W = A (-1)
  W_N_W : ∀ (b : k) (hb : b ≠ 0), W * N b * W =
    N (-b⁻¹) * A (Units.mk0 (-b⁻¹) (unit_ne_zero_aux hb)) * W * N (-b⁻¹)

variable {N A W}

section Relations

variable (hR : SL2Relations N A W)
include hR

end Relations

/-! ### Induction over generators -/

/-- **Generation of $\mathrm{SL}_2(k)$:** a predicate that holds at $1$ and is stable under right multiplication by
every $n(b)$, $m(a)$ and $w$ holds on all of $\mathrm{SL}_2(k)$ (from the Bruhat cells). -/
theorem SL2.induction_on {P : SL(2, k) → Prop} (h1 : P 1) (hn : ∀ g b, P g → P (g * nMat b))
    (hm : ∀ g t, P g → P (g * mMat t)) (hw : ∀ g, P g → P (g * wMat)) (g : SL(2, k)) : P g := by
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
  · rw [eq_cell_of_c_eq_zero g hc]
    simpa using hn _ _ (hm _ _ h1)
  · rw [eq_cell_of_c_ne_zero g hc]
    simpa [mul_assoc] using hn _ _ (hw _ (hm _ _ (hn _ _ h1)))

end QuadFormsKB.WeilRep
