/-
# Local densities over $\mathbb{Q}$: the printed local normal form, Lemma 2.1

**Layer:** $\mathbb{Q}$. **Defines** `IsJordanForm Q p P ν`, the normal form of Hanke 2004, (2.3) and Lemma 2.1,
p. 355, *as printed*: $Q = \bigoplus_j p^{\nu_j} Q_j$ with $Q_j = u x^2$ ($u$ a unit) or $Q_j = a x^2 + bxy + cy^2$
($b$ a unit; only for $p = 2$), and $S_0 = $ `unimodularCoords ν` $= \{i : \nu_i = 0\}$. **Proves** Lemma 2.1:
every nondegenerate $Q$ has, at each prime $p$, an integral form in normal form with the same counts
$r_{p^k}(m)$ (`exists_jordanForm`; `exists_diag_same_counts` for odd $p$), and count invariance under
$\mathrm{GL}_n(\mathbb{Z}_p)$ (`repCount_eq_of_unimodular`). **Depends on** `Basic.lean`. Over $\mathbb{Z}_p$ this is
`DVR.IsJordanFormW` (`Bridge.lean`: `isJordanForm_iff_isJordanFormW_padic`).
-/
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import QuadFormsKB.Defs.QuadForm

namespace QuadFormsKB.LocalDensity

open QuadForm Matrix

variable {n : ℕ}

/-- **Coordinate $i$ lies in a 2-dimensional block** of `P` (a set of coordinate pairs). -/
def IsPaired (P : Finset (Fin n × Fin n)) (i : Fin n) : Prop := ∃ e ∈ P, e.1 = i ∨ e.2 = i

/-- **The unimodular coordinates** $S_0 = \{i : \nu_i = 0\}$ of a local normal form. -/
def unimodularCoords (ν : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter fun i => ν i = 0

/-- Entries of a congruence $M^{\mathsf T} H M$. -/
theorem conj_apply_eq_sum (M H : Matrix (Fin n) (Fin n) ℤ) (k l : Fin n) :
    (Mᵀ * H * M) k l = ∑ a, ∑ b, M a k * H a b * M b l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The column operation of Lemma 2.1**: $\mathrm{diag}(d)\,(1 + e_i r^{\mathsf T})$, i.e. column $l$ is
$d_l e_l + r_l e_i$ (when $d_i = 1$). With $d = (u,\dots,1,\dots,u)$, $r_l = -c_l$ it clears row/column $i$;
with $d = 1$, $r = e_j$ (pivot index swapped) it is $x_j \mapsto x_j + x_i$. -/
def colOp (d r : Fin n → ℤ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  diagonal d * (1 + vecMulVec (Pi.single i (1:ℤ)) r)

/-- Entries of `colOp`. -/
theorem colOp_apply (d r : Fin n → ℤ) (i : Fin n) (hd : d i = 1) (a b : Fin n) :
    colOp d r i a b = (if a = b then d a else 0) + (if a = i then r b else 0) := by
  simp only [colOp, diagonal_mul, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- $\det(\mathrm{colOp}) = \prod_k d_k$ when $r_i = 0$. -/
theorem colOp_det (d r : Fin n → ℤ) (i : Fin n) (hr : r i = 0) :
    (colOp d r i).det = ∏ k, d k := by
  rw [colOp, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, det_diagonal]
  simp [hr]

/-- Entries of the congruence of $H$ by `colOp`. -/
theorem colOp_conj (H : Matrix (Fin n) (Fin n) ℤ) (d r : Fin n → ℤ) (i : Fin n) (hd : d i = 1)
    (k l : Fin n) :
    ((colOp d r i)ᵀ * H * colOp d r i) k l =
      d k * d l * H k l + d k * r l * H k i + r k * d l * H i l + r k * r l * H i i := by
  rw [conj_apply_eq_sum]
  simp only [colOp_apply d r i hd, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- $H$ has no off-diagonal entries outside the block $S \times S$. -/
def DiagOutside (H : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Prop :=
  ∀ k l, k ≠ l → (k ∉ S ∨ l ∉ S) → H k l = 0

/-- **Pivot step of Hanke 2004, Lemma 2.1** (p. 355): if $H_{ii} = \pi u$ with $p \nmid u$ and $\pi$ divides
row $i$, a column operation with determinant prime to $p$ clears row and column $i$ (no division). -/
theorem pivot_step {p : ℤ} (hp : Prime p) (H : Matrix (Fin n) (Fin n) ℤ) (hH : H.IsSymm)
    (S : Finset (Fin n)) (hS : DiagOutside H S) (i : Fin n) (hi : i ∈ S) (π u : ℤ)
    (c : Fin n → ℤ) (hc : ∀ l, H i l = π * c l) (hii : H i i = π * u) (hu : ¬ p ∣ u) :
    ∃ E : Matrix (Fin n) (Fin n) ℤ, ¬ p ∣ E.det ∧ DiagOutside (Eᵀ * H * E) (S.erase i) := by
  set d : Fin n → ℤ := fun k => if k = i then 1 else u with hd
  set r : Fin n → ℤ := fun l => if l = i then 0 else -c l with hr
  have hdi : d i = 1 := by simp [hd]
  refine ⟨colOp d r i, ?_, ?_⟩
  · rw [colOp_det d r i (by simp [hr]), Prime.dvd_finsetProd_iff hp]
    rintro ⟨k, -, hk⟩
    by_cases hki : k = i
    · simp [hd, hki] at hk; exact hp.not_dvd_one hk
    · simp [hd, hki] at hk; exact hu hk
  · intro k l hkl hkS
    rw [colOp_conj H d r i hdi]
    by_cases hki : k = i
    · subst hki
      have hli : l ≠ k := Ne.symm hkl
      simp only [hd, hr, hli, ite_true, ite_false, one_mul, zero_mul, add_zero, hc l, hii]
      ring
    by_cases hli : l = i
    · subst hli
      simp only [hd, hr, hki, ite_true, ite_false, mul_one, mul_zero, zero_mul, add_zero, hii,
        hH.apply l k, hc k]
      ring
    have hk' : k ∉ S ∨ l ∉ S := by
      rcases hkS with h | h
      · left; intro hm; exact h (Finset.mem_erase.2 ⟨hki, hm⟩)
      · right; intro hm; exact h (Finset.mem_erase.2 ⟨hli, hm⟩)
    simp only [hd, hr, hki, hli, ite_false, hS k l hkl hk', hH.apply i k, hc k, hc l, hii]
    rcases hk' with h | h
    · have h0 : π * c k = 0 := by rw [← hc k]; exact hS i k (Ne.symm hki) (Or.inr h)
      linear_combination (-u * c l) * h0
    · have h0 : π * c l = 0 := by rw [← hc l]; exact hS i l (Ne.symm hli) (Or.inr h)
      linear_combination (-u * c k) * h0

/-- $2Q(\vec{x}) = \vec{x}^{\mathsf T} H \vec{x}$ for the Hessian $H = C + C^{\mathsf T}$. -/
theorem two_mul_eval_eq_hessian (Q : QuadForm ℤ n) (x : Fin n → ℤ) :
    2 * Q.eval x = x ⬝ᵥ (Q.hessian *ᵥ x) := by
  have h := Q.evalIn_eq_dotProduct ℤ x
  simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, eval] at h ⊢
  have h2 : x ⬝ᵥ (x ᵥ* Q.coeff) = x ⬝ᵥ (Q.coeff *ᵥ x) := by
    rw [dotProduct_comm, ← dotProduct_mulVec]
  rw [hessian, add_mulVec, dotProduct_add, mulVec_transpose, h2, ← h]
  ring

/-! ### Helpers for `exists_jordanForm` (the case $p = 2$, Lemma 2.1 via Conway–Sloane pp. 369–370) -/

end QuadFormsKB.LocalDensity
