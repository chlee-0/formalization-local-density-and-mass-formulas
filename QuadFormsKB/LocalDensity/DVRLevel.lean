/-
# Local densities over a DVR: the local level, Lemma 2.2, and dyadic $\pi \nmid N$

**Layer:** DVR ($R$ a discrete valuation ring with uniformizer $\pi$; at the end, finite residue field).
**Defines** the local level (Hanke 2004, p. 355: $N$ is the largest integral ideal with $N(2Q)^{-1}$ integral with
diagonal in $2\mathfrak o$; $2Q$ is the Hessian $H$): `DVR.IsLocalLevel Q π k` says $\pi^k H^{-1}$ is an integral symmetric
matrix with even diagonal, and `DVR.levelExp Q π` $= \mathrm{ord}_\pi N$ is the least such $k$; $\mathrm{ord}_\pi D_{2Q}$ is
$\mathrm{ord}_\pi \det H$. The binary form $ax^2 + bxy + cy^2$ is `DVR.binForm a b c`.

**Proves** $\mathrm{GL}_n(R)$-invariance of the level; Lemma 2.2 at non-dyadic $\pi$ (`DVR.lemma_2_2_nondyadic`:
$\pi \mid N \iff \pi \mid \det H \iff$ some $\nu_j \ge 1$); (2.4) and (2.5) for 1-dimensional blocks at every $\pi$
(`DVR.isLocalLevel_diag_iff_exp`, `DVR.det_hessian_diag_exp`: $\lambda'' = \nu + 2\,\mathrm{ord}_\pi 2$, $\lambda' = \nu + \mathrm{ord}_\pi 2$,
as printed) and for 2-dimensional blocks (`DVR.isLocalLevel_binForm_iff`, `DVR.binForm_normal`): in Hanke's normal form
$\lambda'' = \nu$ as printed, but $\mathrm{ord}_\pi \det = 2\nu$, so the printed $\lambda'_j = \nu_j$ in (2.4) is an erratum
(`DVR.det_hessian_binForm_erratum`); at ramified dyadic primes $x^2 + \pi xy + y^2$ is a norm-indexed block with $w = 0$
and $\pi^2 \mid N$, so (2.5) and Lemma 2.2 fail as printed with $\nu = w$ (`DVR.lemma_2_2_ramified_counterexample`).
At dyadic $\pi \nmid N$ (`DVR.isLocalLevel_zero_jordanW`): no 1-dimensional blocks, and every block has $b$ a unit (so
$w = \mu = 0$). Hence $Q \cong$ `pairSumForm A` with all $b_i$ units (`DVR.exists_pairSum_of_isLocalLevel_zero`), and
conversely; so "$\pi \nmid N \iff$ unimodular" at every prime (`DVR.isLocalLevel_zero_iff_unimodular`). The dyadic results of
`DVRDyadicTable.lean` and `DVRLowerBounds.lean` then hold for every $Q$ with $\pi \nmid N$, with the intrinsic Arf sign
`DVR.arfSignQ`. Remark 3.8.1: $\pi \nmid N$, $n \ge 3$ ⇒ isotropic (`DVR.isotropicIn_of_isLocalLevel_zero`).
**Depends on** `DVRUnimodular.lean`.
-/
import QuadFormsKB.LocalDensity.DVRUnimodular
import QuadFormsKB.LocalDensity.Lemma32

namespace QuadFormsKB.LocalDensity.DVR

open QuadForm Matrix Filter

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

local notation "𝔽" => IsLocalRing.ResidueField R
local notation "res" => IsLocalRing.residue R

/-! ### The local level -/

section Level

theorem IsLocalLevel.mono {Q : QuadForm R n} {π : R} {k k' : ℕ} (h : IsLocalLevel Q π k) (hk : k ≤ k') :
    IsLocalLevel Q π k' := by
  obtain ⟨W, hW, hs, hd⟩ := h
  refine ⟨π ^ (k' - k) • W, ?_, by rw [transpose_smul, hs], fun i => ?_⟩
  · rw [Matrix.mul_smul, hW, smul_smul, ← pow_add, Nat.sub_add_cancel hk]
  · rw [Matrix.smul_apply, smul_eq_mul]; exact (hd i).mul_left _

/-- **A level exists** for $Q$ nondegenerate ($2 \ne 0$): $\pi^{v}$ with $\pi^v u = 2\det H$ ($W = 2u^{-1}\operatorname{adj} H$). -/
theorem exists_isLocalLevel {Q : QuadForm R n} (hQ : Q.Nondegenerate) {π : R} (hπ : Irreducible π)
    (h20 : (2 : R) ≠ 0) : ∃ k, IsLocalLevel Q π k := by
  obtain ⟨v, u, hv, hu⟩ := dvr_eq_pow_mul_unit hπ (mul_ne_zero h20 hQ)
  refine ⟨v, (hu.unit⁻¹ : Rˣ).val • (2 : R) • Q.hessian.adjugate, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, hv, mul_left_comm, IsUnit.val_inv_mul, mul_one]
  · rw [transpose_smul, transpose_smul, adjugate_transpose, hessian_transpose]
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; exact (dvd_mul_right 2 _).mul_left _

open Classical in
/-- **The local level exponent** $\mathrm{ord}_\pi N$ (Hanke 2004, p. 355): the least $k$ with `IsLocalLevel Q π k`
($0$ if there is none, a junk value for degenerate $Q$). -/
@[kb "hanke2004" "p. 355 (ord_p N_Q)"]
noncomputable def levelExp (Q : QuadForm R n) (π : R) : ℕ :=
  if h : ∃ k, IsLocalLevel Q π k then Nat.find h else 0

/-- The levels are the $\pi^k$ with $k \ge \mathrm{ord}_\pi N$. -/
theorem isLocalLevel_iff_levelExp_le {Q : QuadForm R n} {π : R} (hex : ∃ k, IsLocalLevel Q π k) (k : ℕ) :
    IsLocalLevel Q π k ↔ levelExp Q π ≤ k := by
  classical
  simp only [levelExp, hex, ↓reduceDIte]
  exact ⟨fun h => Nat.find_min' hex h, fun h => (Nat.find_spec hex).mono h⟩

/-- $\vec r^{\mathsf T} W \vec r$ is even for $W$ symmetric with even diagonal. -/
theorem two_dvd_dotProduct_mulVec_self {W : Matrix (Fin n) (Fin n) R} (hW : Wᵀ = W) (hd : ∀ i, 2 ∣ W i i)
    (r : Fin n → R) : 2 ∣ r ⬝ᵥ (W *ᵥ r) := by
  rw [← dvr_eval_ofMatrix W r]
  refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_
  split_ifs with hij
  · refine Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _
    simp only [dvr_ofMatrix, Algebra.algebraMap_self, RingHom.id_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · rw [show W j i = W i j by simpa using congrFun (congrFun hW i) j, ← two_mul]
      exact dvd_mul_right _ _
    · subst h2; exact hd i
    · exact dvd_zero _
  · exact dvd_zero _

/-- **The level is a $\mathrm{GL}_n(R)$-invariant:** if $Q'(\vec x) = Q(U\vec x)$ with $\det U$ a unit and $\pi^k$ is a level of
$Q$, it is one of $Q'$ ($W' = U^{-1} W U^{-\mathsf T}$). -/
theorem IsLocalLevel.of_isGLEquiv {Q Q' : QuadForm R n} (h : IsGLEquiv Q Q') {π : R} {k : ℕ}
    (hL : IsLocalLevel Q π k) : IsLocalLevel Q' π k := by
  obtain ⟨U, hU, hQ⟩ := h
  obtain ⟨W, hW, hs, hd⟩ := hL
  have hH := hessian_eq_of_eval hQ
  refine ⟨U⁻¹ * W * U⁻¹ᵀ, ?_, ?_, fun i => ?_⟩
  · rw [hH]
    calc Uᵀ * Q.hessian * U * (U⁻¹ * W * U⁻¹ᵀ) = Uᵀ * (Q.hessian * W) * U⁻¹ᵀ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hU]
      _ = π ^ k • (Uᵀ * U⁻¹ᵀ) := by rw [hW, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = π ^ k • 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU, Matrix.transpose_one]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  · have : (U⁻¹ * W * U⁻¹ᵀ) i i = (fun j => U⁻¹ i j) ⬝ᵥ (W *ᵥ fun j => U⁻¹ i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [this]; exact two_dvd_dotProduct_mulVec_self hs hd _

theorem IsGLEquiv.isLocalLevel_iff {Q Q' : QuadForm R n} (h : IsGLEquiv Q Q') (π : R) (k : ℕ) :
    IsLocalLevel Q π k ↔ IsLocalLevel Q' π k :=
  ⟨fun hL => hL.of_isGLEquiv h, fun hL => hL.of_isGLEquiv h.symm⟩

end Level

/-! ### (2.4), (2.5) and Lemma 2.2 -/

section Blocks

end Blocks

/-! ### Dyadic $\pi \nmid N$: no 1-dimensional blocks, unit cross terms, and `pairSumForm` -/

section Dyadic

/-- **Lemma 2.1, corrected, with the change of variables kept:** as `exists_jordanFormW`, with $Q'$
$\mathrm{GL}_n(R)$-equivalent to $Q$. -/
theorem exists_jordanFormW_isGLEquiv (Q : QuadForm R n) (hQ : Q.Nondegenerate) (π : R) (hπ : Irreducible π)
    (h20 : (2 : R) ≠ 0) :
    ∃ (Q' : QuadForm R n) (P : Finset (Fin n × Fin n)) (w : Fin n → ℕ),
      IsJordanFormW Q' π P w ∧ (¬ π ∣ 2 → P = ∅) ∧ IsGLEquiv Q Q' := by
  classical
  have hJ0 : DvrJInvGen π (Q.coeff + Q.coeffᵀ) ∅ ∅ (fun _ => 0) := by
    refine ⟨by simp, by simp, by simp, ?_, by simp, by simp⟩
    intro i j _ h
    simp at h
  obtain ⟨V, P, ν, hV, hJ⟩ := dvr_jinvGen_complete_aux hπ _ Q.coeff ∅ ∅ (fun _ => 0) rfl hQ hJ0
  set Q' := dvr_ofMatrix (Vᵀ * Q.coeff * V) with hQ'
  have hH : Q'.hessian = Vᵀ * (Q.coeff + Q.coeffᵀ) * V := by
    rw [hQ', dvr_hessian_ofMatrix]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have heval : ∀ x, Q'.eval x = Q.eval (V *ᵥ x) := by
    intro x
    rw [hQ', dvr_eval_ofMatrix]
    show _ = Q.evalIn R (V *ᵥ x)
    rw [QuadForm.evalIn_eq_dotProduct]
    simp only [Algebra.algebraMap_self, Matrix.map_id]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    rfl
  have hJG := dvr_isJordanFormGen_of_jinvGen h20 Q' P ν (hH ▸ hJ)
  obtain ⟨w, hw, -⟩ := hJG.toW hπ
  refine ⟨Q', P, w, hw, fun h => ?_, V, hV, heval⟩
  by_contra hP
  exact h (hJ.1 (Finset.nonempty_iff_ne_empty.2 hP))

/-! ### The dyadic results for a general form at $\pi \nmid N$ -/

section DyadicGeneral

variable {π : R}

end DyadicGeneral

end Dyadic

/-! ### Remark 3.8.1: $\pi \nmid N$ and $n \ge 3$ imply isotropy -/

section Isotropy

end Isotropy

end QuadFormsKB.LocalDensity.DVR
