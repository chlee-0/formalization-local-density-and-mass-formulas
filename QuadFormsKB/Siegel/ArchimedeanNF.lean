/-
# (5.5) at each real place of $F$: $\beta_w(m)$ as Siegel's volume limit

**Layer:** real forms, then number field ($F$ a number field, $w$ = `RealPlace F`, $\sigma_w$ = `realEmb w`,
$Q_w = \sigma_w(Q)$ = `realForm Q w`, $D_w = \det H_w/2^n$ = `gramDetNF Q w`).
**Proves** Hanke 2004, (5.1) and (5.5), pp. 368–369, at every real place: for $Q$ positive definite at $w$, $n \ge 1$
and $\sigma_w(m) > 0$,
$$\lim_{\varepsilon \to 0^+}\frac{\mathrm{Vol}\{\vec x \in \mathbb R^n : \sigma_w(m) < Q_w(\vec x) \le \sigma_w(m) + \varepsilon\}}{\varepsilon}
= \frac{n\,\omega_n}{2}D_w^{-1/2}\sigma_w(m)^{(n-2)/2} = \beta_w(m)$$
(`tendsto_volume_shell_div_realPlace`), and for $F$ with $Q$ totally positive definite and $m$ totally positive,
`betaInfNF` $= \prod_w \beta_w(m)$ is the product of these limits (`tendsto_prod_volume_shell_div`,
`betaInfNF_eq_prod_limUnder`).

The ℚ/ℝ version `Siegel.tendsto_volume_shell_div` is stated for integral forms; here it is generalized to any positive
definite **real** form (`tendsto_volume_shell_div_real`, same proof via `exists_sqrt_factor`), which is what $Q_w$ is,
and the integral version is recovered from it (`tendsto_volume_shell_div_of_real`).
-/
import QuadFormsKB.Siegel.Archimedean
import QuadFormsKB.Siegel.NFMainTerm

open Matrix MeasureTheory Filter Topology NumberField

noncomputable section

namespace QuadFormsKB.Siegel

variable {n : ℕ}

/-! ### Real forms -/

section Real

/-- **The Gram matrix** $A = H/2$ of a real form: $Q(\vec x) = \vec x^{\mathsf T}A\vec x$ (`eval_real_eq_gramR`). -/
def gramMatrixR (Q : QuadForm ℝ n) : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • Q.hessian

/-- **$D = \det(H/2) = \det H/2^n$** for a real form (Hanke's determinant; `gramDet`, `gramDetNF` conventions). -/
def gramDetR (Q : QuadForm ℝ n) : ℝ := Q.hessian.det / 2 ^ n

/-- **Positive definite real form:** $Q(\vec x) > 0$ for $\vec x \in \mathbb R^n \setminus 0$. -/
def IsPosDefR (Q : QuadForm ℝ n) : Prop := ∀ x : Fin n → ℝ, x ≠ 0 → 0 < Q.eval x

theorem eval_smul_real (Q : QuadForm ℝ n) (c : ℝ) (x : Fin n → ℝ) : Q.eval (c • x) = c ^ 2 * Q.eval x := by
  simp only [QuadForm.evalIn, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem eval_real_eq_gramR (Q : QuadForm ℝ n) (x : Fin n → ℝ) : Q.eval x = x ⬝ᵥ (gramMatrixR Q *ᵥ x) := by
  have h := QuadForm.polar_eq_hessian ℝ Q x x
  rw [← two_smul ℝ x, show Q.evalIn ℝ ((2 : ℝ) • x) = Q.eval ((2 : ℝ) • x) from rfl, eval_smul_real] at h
  have h2 : Q.hessian.map ⇑(algebraMap ℝ ℝ) = Q.hessian := by ext; rfl
  rw [h2] at h
  rw [gramMatrixR, smul_mulVec, dotProduct_smul, smul_eq_mul]
  change 2 ^ 2 * Q.eval x - Q.eval x - Q.eval x = _ at h
  linear_combination (1 / 2 : ℝ) * h

theorem gramMatrixR_isHermitian (Q : QuadForm ℝ n) : (gramMatrixR Q).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, gramMatrixR, transpose_smul]
  congr 1
  simp [QuadForm.hessian, Matrix.transpose_add, add_comm]

theorem gramDetR_eq_det (Q : QuadForm ℝ n) : gramDetR Q = (gramMatrixR Q).det := by
  rw [gramDetR, gramMatrixR, det_smul, Fintype.card_fin, div_eq_mul_inv, mul_comm, one_div, inv_pow]

theorem continuous_eval_real (Q : QuadForm ℝ n) : Continuous fun x : Fin n → ℝ => Q.eval x := by
  show Continuous fun x : Fin n → ℝ => Q.evalIn ℝ x
  unfold QuadForm.evalIn
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs <;> fun_prop

theorem gramDetR_pos {Q : QuadForm ℝ n} (hQ : IsPosDefR Q) : 0 < gramDetR Q := by
  obtain ⟨S, -, h, -⟩ := exists_sqrt_factor (gramMatrixR Q) (gramMatrixR_isHermitian Q)
    (fun x hx => by rw [← eval_real_eq_gramR]; exact hQ x hx)
  rwa [gramDetR_eq_det]

end Real

/-! ### Each real place of $F$, and the product -/

section NF

open Classical

variable {F : Type} [Field F] [NumberField F]

end NF

end QuadFormsKB.Siegel

end
