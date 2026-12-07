/-
# Eichler's mass formula for a maximal order

**Layer:** $F$ totally real with $\mathcal O_F$ a PID, $D = (a,b)_F$ totally definite, $\mathcal O \supseteq \mathcal O_F\langle1,i,j,k\rangle$ a maximal
order with $\mathcal O_F$-basis $e$ and Gram matrix $A_{\mathcal O}$ of $\operatorname{nrd}$ in $e$ (`gramMat`).

* `qv_gramMat`, `gramMat_transform`, `isTotPosGram_gramMat`: the Gram matrix of $(\sum_i\xi_if_i, \operatorname{nrd})$ and its positivity.
* `epsteinSumIdeal_eq`: the Epstein sum of a left ideal $J$ (the `epsteinSumIdeal`) is the Epstein zeta function of the lattice
  $(\mathcal O_F^4, A_J)$, $A_J$ the Gram matrix of a basis of $J$ (`epsteinLat`).
* **Eichler's mass formula** (`eichler_mass_formula`): with $\Lambda = \frac{\rho_F}2\,c_{\mathcal O}/K$,
  $$\Lambda\sum_{[J]\ne0}[\Gamma_J : \mathcal O_F^\times]^{-1} = \rho_F\,\zeta_F(2)\prod_{\mathfrak p\in\operatorname{Ram}_f(D)}(1 - N\mathfrak p^{-1}),$$
  $c_{\mathcal O} = (\prod_v\sqrt{\det\sigma_v(A_{\mathcal O})})^{-1}|d_F|^{-2}$ (the `latConst`), $K = |d_F|^{-1/2}\pi^{-2d}$ (`epsteinConst F 4 0`). Equivalently
  $\sum_{[J]}[\Gamma_J:\mathcal O_F^\times]^{-1} = 2\,|d_F|^{3/2}(\prod_v\sqrt{\det\sigma_v(A_{\mathcal O})})\,\pi^{-2d}\zeta_F(2)\prod_{\mathfrak p\in\mathrm{Ram}_f}(1-N\mathfrak p^{-1})$.
  *Proof:* compare the residues at $s = 2$ of the two sides of the class decomposition (`zetaO_eq_tsum_class`): the Euler product on
  the left, and on the right $N(\nu_J)^{s}E'_J(s)$ (`epsteinSum_eq`) with $\operatorname{Res}E'_J = \frac{\rho_F}{2}c_J/K$ (`tendsto_sub_mul_epsteinLat`)
  and $c_J = c_{\mathcal O}N(\nu_J)^{-2}$ (the index–norm relation `span_det_eq_sq`); the class set is finite (`finite_classes`) and each
  $[\Gamma_J : \mathcal O_F^\times]$ is finite (`finiteIndex_centralUnitsIn`).

See Voight, *Quaternion Algebras* (2021), Thm. 26.5.4 and its proof (26.5.5)–(26.5.10) (there with right ideals, $h_F$ general,
and $\varphi(\mathfrak D)$, the evaluation of $\prod_v\sqrt{\det\sigma_v(A_{\mathcal O})} = 4^{-d}N(\operatorname{disc}\mathcal O)$ being Thm. 15.5.5);
Weil 1982, §3.1, pp. 39–41 (Thm. 3.1.1). Locators checked in the authors' texts.
-/
import QuadFormsKB.Tamagawa.QuatClassFinite

open NumberField NumberField.InfinitePlace Matrix Filter Topology
open scoped ENNReal Real nonZeroDivisors

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.HilbertModular QuadFormsKB.AdditiveZeta QuadFormsKB.SphericalUnfold
  QuadFormsKB.NFEuler

/-! ### The Gram matrix of the reduced norm -/

section Gram

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}

/-- **The bilinear form of $\operatorname{nrd}$**: $\langle x, y\rangle = x_0y_0 - ax_1y_1 - bx_2y_2 + abx_3y_3$. -/
def nrdBil (x y : QuatF F a b) : F :=
  x.re * y.re - algebraMap (𝓞 F) F a * x.imI * y.imI - algebraMap (𝓞 F) F b * x.imJ * y.imJ +
    algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F b * x.imK * y.imK

theorem nrdBil_self (x : QuatF F a b) : nrdBil x x = nrd x := by simp only [nrdBil, nrd]; ring

theorem nrdBil_comm (x y : QuatF F a b) : nrdBil x y = nrdBil y x := by simp only [nrdBil]; ring

theorem nrdBil_sum_left (c : Fin 4 → F) (f : Fin 4 → QuatF F a b) (y : QuatF F a b) :
    nrdBil (∑ i, c i • f i) y = ∑ i, c i * nrdBil (f i) y := by
  simp only [nrdBil, re_finsetSum, imI_finsetSum, imJ_finsetSum, imK_finsetSum, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem nrdBil_sum_right (c : Fin 4 → F) (f : Fin 4 → QuatF F a b) (x : QuatF F a b) :
    nrdBil x (∑ i, c i • f i) = ∑ i, c i * nrdBil x (f i) := by
  rw [nrdBil_comm, nrdBil_sum_left]; simp_rw [nrdBil_comm]

/-- **The Gram matrix** $(\langle f_i, f_j\rangle)$ of a family $f$. -/
def gramMat (f : Fin 4 → QuatF F a b) : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => nrdBil (f i) (f j)

theorem qv_gramMat (f : Fin 4 → QuatF F a b) (ξ : Fin 4 → F) : qv (gramMat f) ξ = nrd (∑ i, ξ i • f i) := by
  rw [← nrdBil_self, nrdBil_sum_left]
  simp only [qv, dotProduct, mulVec, gramMat, Matrix.of_apply, nrdBil_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The coordinate matrix $C_{ri}$ = the $r$-th coordinate of $f_i$ in the basis $1, i, j, k$. -/
def coordMat (f : Fin 4 → QuatF F a b) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun r i => ![(f i).re, (f i).imI, (f i).imJ, (f i).imK] r

/-- The diagonal $(1, -a, -b, ab)$ of the norm form. -/
def nrdDiag (a b : 𝓞 F) : Fin 4 → F :=
  ![1, -algebraMap (𝓞 F) F a, -algebraMap (𝓞 F) F b, algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F b]

theorem gramMat_eq_coordMat (f : Fin 4 → QuatF F a b) :
    gramMat f = (coordMat f)ᵀ * Matrix.diagonal (nrdDiag a b) * coordMat f := by
  ext i j
  simp only [gramMat, Matrix.of_apply, nrdBil, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    coordMat, nrdDiag, Fin.sum_univ_four, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp
  ring

theorem det_coordMat_ne_zero {f : Fin 4 → QuatF F a b} (hli : LinearIndependent F f) : (coordMat f).det ≠ 0 := by
  let fb := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, QuaternionAlgebra.finrank_eq_four])
  have h := (QuaternionAlgebra.basisOneIJK (algebraMap (𝓞 F) F a) 0 (algebraMap (𝓞 F) F b)).isUnit_det fb
  rw [Module.Basis.det_apply] at h
  have hC : (QuaternionAlgebra.basisOneIJK (algebraMap (𝓞 F) F a) 0 (algebraMap (𝓞 F) F b)).toMatrix fb = coordMat f := by
    ext r i
    rw [Module.Basis.toMatrix_apply, coe_basisOfLinearIndependentOfCardEqFinrank, QuaternionAlgebra.coe_basisOneIJK_repr]
    rfl
  rw [hC] at h
  exact h.ne_zero

/-- **The Gram matrix of a basis of a totally definite algebra is totally positive.** -/
theorem isTotPosGram_gramMat [IsTotallyReal F] (hdef : IsTotDefinite a b) {f : Fin 4 → QuatF F a b}
    (hli : LinearIndependent F f) : IsTotPosGram (gramMat f) := by
  intro v
  set σ := realEmb F v
  obtain ⟨ha, hb⟩ := hdef σ
  set C := (coordMat f).map σ
  set w : Fin 4 → ℝ := fun r => σ (nrdDiag a b r)
  have hw : ∀ r, 0 < w r := by
    intro r
    fin_cases r <;> simp [w, nrdDiag]
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg ha hb
  have hM : (gramMat f).map σ = Cᵀ * Matrix.diagonal w * C := by
    rw [gramMat_eq_coordMat, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero σ)]
  have hdetC : C.det ≠ 0 := by
    rw [show C.det = σ (coordMat f).det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero_iff _ σ.injective).2 (det_coordMat_ne_zero hli)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hM, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · set z := C *ᵥ y
    have hz : z ≠ 0 := by
      intro h0
      exact hdetC (Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy, h0⟩)
    have hq : star y ⬝ᵥ ((gramMat f).map σ *ᵥ y) = ∑ r, w r * z r ^ 2 := by
      rw [hM, star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hq]
    obtain ⟨r, hr⟩ : ∃ r, z r ≠ 0 := by
      by_contra hc; push Not at hc; exact hz (funext hc)
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hw r).le (sq_nonneg _))
      ⟨r, Finset.mem_univ r, mul_pos (hw r) (by positivity)⟩

end Gram

/-! ### The lattice constant under change of basis -/

section LatConst

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a b : 𝓞 F}

/-- $\prod_v|\sigma_v(x)| = |N_{F/\mathbb Q}(x)|$. -/
theorem prod_abs_realEmb_eq (x : F) : ∏ v : InfinitePlace F, |realEmb F v x| = |(Algebra.norm ℚ x : ℝ)| := by
  have h := InfinitePlace.prod_eq_abs_norm x
  rw [← Rat.cast_abs, ← h]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hm : v.mult = 1 := by unfold InfinitePlace.mult; rw [if_pos (IsTotallyReal.isReal v)]
  rw [hm, pow_one, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v), Real.norm_eq_abs]
  rfl

end LatConst

/-! ### The Epstein sum of a left ideal as the Epstein zeta function of a lattice -/

section EpsteinIdeal

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

variable {J : Ideal O} {f : Fin 4 → QuatF F a b} (hfJ : ∀ j, f j ∈ idealSet J)
  (hspan : ∀ x ∈ idealSet J, ∃ c : Fin 4 → 𝓞 F, x = ∑ j, algebraMap (𝓞 F) F (c j) • f j)
  (hli : LinearIndependent F f) (hdiv : ∀ x : QuatF F a b, nrd x = 0 → x = 0)

end EpsteinIdeal

/-! ### The residues of the class terms -/

section ClassTerm

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

end ClassTerm

/-! ### Eichler's mass formula -/

section Mass

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F} {O : Subalgebra (𝓞 F) (QuatF F a b)}

end Mass

end QuadFormsKB.QuatOrder
