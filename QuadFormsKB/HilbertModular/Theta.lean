import QuadFormsKB.HilbertModular.DiagGaussian
import QuadFormsKB.HilbertModular.ThetaGamma0
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Monotonicity
import Mathlib.Topology.Separation.CompletelyRegular
import QuadFormsKB.HilbertModular.Koecher

/-!
# Theta series over a totally real field I: definition, convergence, holomorphy, $q$-expansion

Let $F$ be totally real of degree $d$, with real embeddings $\varphi_v$ (`realEmb F v`, $v$ = `InfinitePlace F`), and
$e(t) = e^{2\pi it}$. A **lattice with a pseudo-basis** in $F^n$ is $L = \bigoplus_i I_ie_i$ for fractional ideals $I_0, \dots,
I_{n-1}$ (`I : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ`); every $\mathcal{O}_F$-lattice has this form in a suitable $F$-basis
(Steinitz), and $L = \mathcal{O}_F^n$ is the case $I_i = \mathcal{O}_F$. Its points are $x = (x_i)$, $x_i = \sum_lk_{il}\beta^{(i)}_l$
with $k \in \mathbb{Z}^{n\times d}$ and $\beta^{(i)}$ = `QuadFormsKB.Analysis.bq (I i)` a $\mathbb{Z}$-basis of $I_i$ (`latVec I k`).
For a symmetric $A \in M_n(F)$ ("Gram matrix") with $\varphi_v(A)$ positive definite at every real place
(`IsTotPosGram A`) and $z \in \mathbb{C}^d$ with $\operatorname{Im}z_v > 0$:
$$\theta_{A,L}(z) = \sum_{x\in L}e\Big(\sum_v\varphi_v(x^{\mathsf T}Ax)\,z_v\Big) = \sum_{x \in L}e\big(\operatorname{Tr}(Q(x)z)\big)
  \qquad(\texttt{thetaLat A I z}).$$

* `summable_norm_thetaTerm`: **absolute convergence** (for $\operatorname{Im} z_v > 0$ at every place);
* `thetaTerm_eq_gaussAt`: each term is a diagonal complex Gaussian $G_b(M\vec k)$ with rates $b = -2iz_v$ and the real
  matrix $M = D\cdot K$ (`blockMat`, `coordMat`): $D$ is block diagonal with the blocks $\varphi_v(A)^{1/2}$, $K$ is block
  diagonal with the blocks $(\varphi_v(\beta^{(i)}_l))_{v,l}$ — the input for the inversion formula (`ThetaInversion.lean`);
* `isHolomorphic_thetaLatH`: $\theta_{A,L}$ is **holomorphic** on $\mathbb{H}^d$ (continuous, holomorphic in each variable);
* For a form $Q$ over $\mathcal{O}_F$ (`QuadForm (𝓞 F) n`): `thetaQ Q z` $= \sum_{x\in\mathcal{O}_F^n}e(\operatorname{Tr}(Q(x)z))$,
  `thetaQ_eq_thetaLat` (it is $\theta_{A,\mathcal{O}_F^n}$ for the Gram matrix $A = \frac12H$, `gramF`), and the
  **$q$-expansion** `hasSum_thetaQ`: $\theta_Q(z) = \sum_{\nu\in\mathcal{O}_F}r_Q(\nu)e(\operatorname{Tr}(\nu z))$ with
  $r_Q(\nu) = \#\{x \in \mathcal{O}_F^n : Q(x) = \nu\}$ finite (`finite_repSet`), and $r_Q(\nu) = 0$ unless $\nu = 0$ or
  $\nu \gg 0$ (`repNumF_eq_zero_of_not_totallyPos`).

See Freitag, *Hilbert Modular Forms*, Ch. I §4 (theta series) [unverified]; Garrett, *Holomorphic Hilbert
Modular Forms*, Ch. 2 [unverified]; Shimura 1978 §1 [unverified]. The $\mathbb{Q}$ version is `QuadFormsKB.Siegel.theta`.
-/

open Matrix NumberField NumberField.InfinitePlace UpperHalfPlane Complex
open scoped MatrixGroups Real nonZeroDivisors Manifold ModularForm

set_option linter.unusedSectionVars false

namespace QuadFormsKB.HilbertModular

noncomputable section

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

local notation "dq" => Module.finrank ℚ F

/-! ### Places indexed by `Fin d` -/

lemma card_infinitePlace : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h := (mixedEquiv (F := F)).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, NumberField.mixedEmbedding.finrank] at h
  exact h.symm

/-- An enumeration $\{0,\dots,d-1\} \simeq$ the real places (used only to index matrices; nothing depends on it). -/
def placeEquiv : Fin (Module.finrank ℚ F) ≃ InfinitePlace F :=
  (Fintype.equivFinOfCardEq (card_infinitePlace (F := F))).symm

/-! ### The real matrices $D$ (Gram square roots) and $K$ (embeddings of the ideal bases) -/

/-- $(\varphi_{v_j}(Y_l))_{j,l}$ for $Y \in F^d$, $v_j$ = `placeEquiv j`. -/
def embMat (Y : Fin (Module.finrank ℚ F) → F) : Matrix (Fin dq) (Fin dq) ℝ :=
  Matrix.of fun j l => realEmb F (placeEquiv j) (Y l)

/-- **The coordinate matrix** $K$ on $\mathbb{R}^{n\times d}$: $K_{(i,j),(i',l)} = \delta_{ii'}\varphi_{v_j}(Y^{(i)}_l)$; so
$(K\vec k)_{(i,j)} = \varphi_{v_j}(\sum_lk_{il}Y^{(i)}_l)$ (`coordMat_mulVec`). -/
def coordMat (Y : Fin n → Fin (Module.finrank ℚ F) → F) : Matrix (Fin n × Fin dq) (Fin n × Fin dq) ℝ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (Matrix.blockDiagonal fun i => embMat (Y i))

/-- **The block matrix** $D$ on $\mathbb{R}^{n\times d}$: $D_{(i,j),(i',j')} = \delta_{jj'}(B_{v_j})_{ii'}$. -/
def blockMat (B : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin dq) (Fin n × Fin dq) ℝ :=
  Matrix.blockDiagonal fun j => B (placeEquiv j)

lemma coordMat_mulVec (Y : Fin n → Fin (Module.finrank ℚ F) → F) (u : Fin n × Fin dq → ℝ)
    (i : Fin n) (j : Fin dq) :
    (coordMat Y *ᵥ u) (i, j) = ∑ l, realEmb F (placeEquiv j) (Y i l) * u (i, l) := by
  simp only [coordMat, Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, embMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hb]
  · simp

lemma coordMat_mulVec_int (Y : Fin n → Fin (Module.finrank ℚ F) → F) (k : Fin n × Fin dq → ℤ)
    (i : Fin n) (j : Fin dq) :
    (coordMat Y *ᵥ fun p => (k p : ℝ)) (i, j) =
      realEmb F (placeEquiv j) (∑ l, (k (i, l) : F) * Y i l) := by
  rw [coordMat_mulVec, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_intCast, mul_comm]

lemma blockMat_mulVec (B : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ) (u : Fin n × Fin dq → ℝ)
    (i : Fin n) (j : Fin dq) :
    (blockMat B *ᵥ u) (i, j) = (B (placeEquiv j) *ᵥ fun i' => u (i', j)) i := by
  simp only [blockMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hb]
  · simp

lemma sum_sq_mulVec (B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    ∑ i, ((B *ᵥ y) i) ^ 2 = y ⬝ᵥ (Bᵀ * B) *ᵥ y := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- **The Gaussian at $M\vec k$, $M = DK$, is the theta term.** If $B_v^{\mathsf T}B_v = \varphi_v(S)$ at every place, then
$G_b(DK\vec k)$ with rates $b_{(i,j)} = w_{v_j}$ is $\exp(-\pi\sum_vw_v\varphi_v(x^{\mathsf T}Sx))$, $x_i = \sum_lk_{il}Y^{(i)}_l$. -/
theorem gaussAt_blockMat_coordMat (S : Matrix (Fin n) (Fin n) F)
    (B : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ v, (B v)ᵀ * B v = S.map (realEmb F v)) (Y : Fin n → Fin (Module.finrank ℚ F) → F)
    (w : InfinitePlace F → ℂ) (k : Fin n × Fin dq → ℤ) :
    gaussAt (fun p => w (placeEquiv p.2)) (blockMat B * coordMat Y) k =
      cexp (-Real.pi * ∑ v, w v *
        (realEmb F v (qv S fun i => ∑ l, (k (i, l) : F) * Y i l) : ℂ)) := by
  unfold gaussAt
  congr 2
  rw [← Matrix.mulVec_mulVec, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← (placeEquiv (F := F)).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [blockMat_mulVec, coordMat_mulVec_int]
  rw [← Finset.mul_sum]
  congr 1
  rw [realEmb_qv, ← hB, ← sum_sq_mulVec]
  push_cast
  rfl

/-! ### Duality: $M^{\mathsf T}M' = 1$ -/

lemma embMat_transpose_mul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (embMat (QuadFormsKB.Analysis.bq I))ᵀ * embMat (QuadFormsKB.Analysis.bq I).traceDual = 1 := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embMat, Matrix.of_apply]
  rw [(placeEquiv (F := F)).sum_comp (fun v => realEmb F v (QuadFormsKB.Analysis.bq I l) *
    realEmb F v ((QuadFormsKB.Analysis.bq I).traceDual l'))]
  simp_rw [← map_mul]
  rw [sum_realEmb, Module.Basis.trace_mul_traceDual, Matrix.one_apply]
  split_ifs <;> simp

lemma coordMat_transpose_mul (I : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (coordMat fun i => QuadFormsKB.Analysis.bq (I i))ᵀ *
      coordMat (fun i => (QuadFormsKB.Analysis.bq (I i)).traceDual) = 1 := by
  rw [coordMat, coordMat, Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  simp_rw [embMat_transpose_mul]
  rw [show (fun _ : Fin n => (1 : Matrix (Fin dq) (Fin dq) ℝ)) = 1 from rfl, Matrix.blockDiagonal_one,
    Matrix.submatrix_one_equiv]

lemma blockMat_transpose_mul (B B' : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, (B v)ᵀ * B' v = 1) : (blockMat B)ᵀ * blockMat B' = 1 := by
  rw [blockMat, blockMat, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  simp_rw [h]
  exact Matrix.blockDiagonal_one

lemma mat_transpose_mul (B B' : InfinitePlace F → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, (B v)ᵀ * B' v = 1) (I : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (blockMat B * coordMat fun i => QuadFormsKB.Analysis.bq (I i))ᵀ *
      (blockMat B' * coordMat fun i => (QuadFormsKB.Analysis.bq (I i)).traceDual) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (blockMat B)ᵀ,
    blockMat_transpose_mul B B' h, Matrix.one_mul, coordMat_transpose_mul]

/-! ### Gram matrices, lattice vectors, the theta series -/

open scoped MatrixOrder in
/-- $B_v = \varphi_v(A)^{1/2}$ (continuous functional calculus). -/
def gramSqrt (A : Matrix (Fin n) (Fin n) F) (v : InfinitePlace F) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (A.map (realEmb F v))

open scoped MatrixOrder in
lemma gramSqrt_spec {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A) (v : InfinitePlace F) :
    (gramSqrt A v)ᵀ = gramSqrt A v ∧ gramSqrt A v * gramSqrt A v = A.map (realEmb F v) := by
  have h0 : 0 ≤ A.map (realEmb F v) := (nonneg_iff_posSemidef).2 (hA v).posSemidef
  have hsa : IsSelfAdjoint (gramSqrt A v) := (CFC.sqrt_nonneg _).isSelfAdjoint
  refine ⟨?_, CFC.sqrt_mul_sqrt_self _ h0⟩
  simpa [Matrix.star_eq_conjTranspose] using hsa.star_eq

open scoped MatrixOrder in
lemma gramSqrt_det_nonneg (A : Matrix (Fin n) (Fin n) F) (v : InfinitePlace F) :
    0 ≤ (gramSqrt A v).det :=
  ((nonneg_iff_posSemidef).1 (CFC.sqrt_nonneg (A.map (realEmb F v)))).det_nonneg

lemma gramSqrt_det {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A) (v : InfinitePlace F) :
    (gramSqrt A v).det = Real.sqrt (A.map (realEmb F v)).det := by
  rw [← (gramSqrt_spec hA v).2, det_mul, Real.sqrt_mul_self (gramSqrt_det_nonneg A v)]

lemma gramSqrt_det_ne_zero {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A) (v : InfinitePlace F) :
    (gramSqrt A v).det ≠ 0 := by
  rw [gramSqrt_det hA]
  exact (Real.sqrt_pos.2 (hA v).det_pos).ne'

lemma gramSqrt_transpose_mul_inv {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (v : InfinitePlace F) : (gramSqrt A v)ᵀ * (gramSqrt A v)⁻¹ = 1 := by
  rw [(gramSqrt_spec hA v).1]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gramSqrt_det_ne_zero hA v))

lemma gramSqrt_transpose_mul_self {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (v : InfinitePlace F) : (gramSqrt A v)ᵀ * gramSqrt A v = A.map (realEmb F v) := by
  rw [(gramSqrt_spec hA v).1, (gramSqrt_spec hA v).2]

/-- **The lattice point** $x = (x_i)$, $x_i = \sum_lk_{il}\beta^{(i)}_l \in I_i$ (`QuadFormsKB.Analysis.latElt`). -/
def latVec (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : Fin n → Fin (Module.finrank ℚ F) → ℤ) :
    Fin n → F :=
  fun i => QuadFormsKB.Analysis.latElt (𝔞 i) (k i)

/-- **The dual lattice point** $\mu = (\mu_i)$, $\mu_i = \sum_lm_{il}\beta^{(i)\vee}_l \in I_i^\vee = I_i^{-1}\mathfrak d^{-1}$
(trace-dual basis, `QuadFormsKB.Analysis.dualElt`). -/
def dualLatVec (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (m : Fin n → Fin (Module.finrank ℚ F) → ℤ) :
    Fin n → F :=
  fun i => QuadFormsKB.Analysis.dualElt (𝔞 i) (m i)

/-- **The theta series of the lattice** $L = \bigoplus_iI_ie_i$ with Gram matrix $A$:
$$\theta_{A,L}(z) = \sum_{x\in L}e\Big(\sum_v\varphi_v(x^{\mathsf T}Ax)z_v\Big),\qquad z \in \mathbb{C}^d,\ \operatorname{Im}z_v > 0$$
(summed over the coordinates $k \in \mathbb{Z}^{n\times d}$ of $x$, `latVec`; junk value $0$ where the series diverges).

Parameters: `A` (Gram matrix over $F$; the form is $Q(x) = x^{\mathsf T}Ax$), `𝔞` (the coefficient ideals $I_i$), `z`. -/
@[kb "freitag1990" "Ch. I §4, theta series [unverified]"]
def thetaLat (A : Matrix (Fin n) (Fin n) F) (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : InfinitePlace F → ℂ) : ℂ :=
  ∑' k : Fin n → Fin (Module.finrank ℚ F) → ℤ, thetaTerm A (latVec 𝔞 k) z

/-- **The theta series of the dual lattice** $L^\# = \bigoplus_iI_i^\vee e_i^*$ (trace dual for $B(x, y) = \operatorname{Tr}(x^{\mathsf T}y)$
in the coordinates $y = 2Ax$) with the dual form $Q^\#(\mu) = \tfrac14\mu^{\mathsf T}A^{-1}\mu$:
$\theta^\#_{A,L}(z) = \sum_{\mu\in L^\#}e\big(\sum_v\varphi_v(Q^\#(\mu))z_v\big)$. For $F = \mathbb{Q}$ this is
`QuadFormsKB.Siegel.thetaDual` ($Q^* = \frac14\vec y^{\mathsf T}A^{-1}\vec y$). -/
@[kb "freitag1990" "Ch. I §4, theta series [unverified]"]
def thetaLatDual (A : Matrix (Fin n) (Fin n) F) (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : InfinitePlace F → ℂ) : ℂ :=
  ∑' m : Fin n → Fin (Module.finrank ℚ F) → ℤ, thetaTerm ((1 / 4 : F) • A⁻¹) (dualLatVec 𝔞 m) z

/-- The real matrix $M = DK$ of the lattice: $(M\vec k)_{(i,j)} = (B_{v_j}\varphi_{v_j}(x))_i$. -/
def latMat (A : Matrix (Fin n) (Fin n) F) (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (Fin n × Fin dq) (Fin n × Fin dq) ℝ :=
  blockMat (gramSqrt A) * coordMat fun i => QuadFormsKB.Analysis.bq (𝔞 i)

/-- The real matrix $M' = D^{-1}K^\vee$ of the dual lattice; $M^{\mathsf T}M' = 1$ (`latMat_transpose_mul`). -/
def dualMat (A : Matrix (Fin n) (Fin n) F) (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Matrix (Fin n × Fin dq) (Fin n × Fin dq) ℝ :=
  blockMat (fun v => (gramSqrt A v)⁻¹) * coordMat fun i => (QuadFormsKB.Analysis.bq (𝔞 i)).traceDual

lemma latMat_transpose_mul {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (latMat A 𝔞)ᵀ * dualMat A 𝔞 = 1 :=
  mat_transpose_mul _ _ (gramSqrt_transpose_mul_inv hA) 𝔞

lemma latMat_det_ne_zero {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (latMat A 𝔞).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (latMat_transpose_mul hA 𝔞)
  rw [det_mul, det_transpose, h, zero_mul, det_one] at this
  exact zero_ne_one this

lemma latVec_curry (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : Fin n × Fin dq → ℤ) :
    latVec 𝔞 (Equiv.curry _ _ _ k) =
      fun i => ∑ l, (k (i, l) : F) * QuadFormsKB.Analysis.bq (𝔞 i) l := rfl

lemma dualLatVec_curry (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (k : Fin n × Fin dq → ℤ) :
    dualLatVec 𝔞 (Equiv.curry _ _ _ k) =
      fun i => ∑ l, (k (i, l) : F) * (QuadFormsKB.Analysis.bq (𝔞 i)).traceDual l := rfl

/-- **Each theta term is a diagonal Gaussian**: $e(\sum_v\varphi_v(Q(x))z_v) = G_b(M\vec k)$ with $b_{(i,j)} = -2iz_{v_j}$. -/
theorem thetaTerm_eq_gaussAt {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : InfinitePlace F → ℂ) (k : Fin n × Fin dq → ℤ) :
    thetaTerm A (latVec 𝔞 (Equiv.curry _ _ _ k)) z =
      gaussAt (fun p => -2 * Complex.I * z (placeEquiv p.2)) (latMat A 𝔞) k := by
  rw [latMat, gaussAt_blockMat_coordMat A _ (gramSqrt_transpose_mul_self hA) _
    (fun v => -2 * Complex.I * z v), thetaTerm, latVec_curry]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring_nf

lemma rate_re_pos {z : InfinitePlace F → ℂ} (hz : ∀ v, 0 < (z v).im) (p : Fin n × Fin dq) :
    0 < (-2 * Complex.I * z (placeEquiv p.2)).re := by
  have := hz (placeEquiv p.2)
  simp [mul_re]
  linarith

/-- **Absolute convergence** of the theta series for $\operatorname{Im} z_v > 0$ at every place. -/
theorem summable_norm_thetaTerm {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A)
    (𝔞 : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) {z : InfinitePlace F → ℂ} (hz : ∀ v, 0 < (z v).im) :
    Summable fun k : Fin n → Fin (Module.finrank ℚ F) → ℤ => ‖thetaTerm A (latVec 𝔞 k) z‖ := by
  have h := summable_norm_gaussAt (latMat A 𝔞) (latMat_det_ne_zero hA 𝔞) _ (rate_re_pos (n := n) hz)
  rw [← (Equiv.curry (Fin n) (Fin dq) ℤ).summable_iff]
  refine h.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← thetaTerm_eq_gaussAt hA]

lemma qv_nonneg {A : Matrix (Fin n) (Fin n) F} (hA : IsTotPosGram A) (v : InfinitePlace F)
    (x : Fin n → F) : 0 ≤ realEmb F v (qv A x) := by
  rw [realEmb_qv]
  simpa using (hA v).posSemidef.dotProduct_mulVec_nonneg (fun i => realEmb F v (x i))

/-! ### Holomorphy on $\mathbb{H}^d$ -/

/-! ### Translations -/

/-! ### Forms over $\mathcal{O}_F$ -/

/-! ### Translations by the inverse different, and the translation part of $\Gamma_0(\mathfrak N)$ -/

end

end QuadFormsKB.HilbertModular
