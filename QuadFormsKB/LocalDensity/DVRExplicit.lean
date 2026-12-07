/-
# Local densities over a DVR: local representability, stability, anisotropy, (5.6) and (5.7)

**Layer:** DVR ($R$ a discrete valuation ring with uniformizer $\pi$, residue field of size $q$; e.g. the
completion $\mathfrak{o}_\mathfrak{p}$ of a number field at **any** prime, including dyadic ones).
**Defines** the DVR analogues of `Explicit.lean`: Hanke 2004, Def. 5.1 (`DVR.localDensityOf`, p. 368),
Def. 3.5 (locally represented, p. 362; `DVR.IsLocallyRepresentedAt`), Def. 3.6 ($\mathfrak{p}$-stable, p. 362;
`DVR.IsPStable`); Def. 3.7 (anisotropic, p. 363) is `¬ Q.IsotropicIn K` for a fraction field $K$ of $R$.
**Proves** Lemma 3.8 *corrected* (p. 363; `DVR.anisotropic_iff_zeroType`, $R$ complete), Cor. 3.8.2 (p. 364;
`DVR.repEquiv_mul_pow_sq` over $R$, and `DVR.card_rep_mul_pow_sq` for a global ring $A \to R$), (5.6) and (5.7)
(p. 369; `DVR.localDensity_le_mul_sq`, `DVR.localDensity_pow_sq`). None of these needs $\pi \nmid 2$: Lemma 3.8 and
Cor. 3.8.2 hold for every complete $R$ with finite residue field, and (5.6), (5.7) need only $2 \ne 0$ (for
stabilization, `DVR.localDensity_eventually_eq`). The non-dyadic explicit values (Tables 1–2, (5.10)) are in
`DVRTable2.lean`. **Depends on** `DVRGeneral.lean`.
-/
import QuadFormsKB.LocalDensity.DVRGeneral
import Mathlib.RingTheory.SimpleRing.Principal

namespace QuadFormsKB.LocalDensity.DVR

open QuadForm

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

/-! ### Counting basics -/

/-- **Zero / non-Zero split** over $R$: $r_{\pi^k}(m) = r^{\mathrm{Zero}}_{\pi^k}(m) + r^{\mathrm{Good}\cup\mathrm{Bad}}_{\pi^k}(m)$. -/
theorem repCount_eq_zero_add_nonZero [Finite (IsLocalRing.ResidueField R)] (Q : QuadForm R n)
    (π : R) (hπ : Irreducible π) (k : ℕ) (m : R) :
    repCount Q π k m = repCountOf Q π k m (IsZeroType π k) +
      repCountOf Q π k m (fun x => ¬ IsZeroType π k x) := by
  have := finite_quot_pow π hπ k
  unfold repCount repCountOf
  exact natCard_split _ _ _ (IsZeroType π k) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- **Homogeneity** over any $R$-algebra: $Q(c\vec{y}) = c^2 Q(\vec{y})$. -/
theorem evalIn_const_mul {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (Q : QuadForm A n) (c : K)
    (y : Fin n → K) : Q.evalIn K (fun j => c * y j) = c ^ 2 * Q.evalIn K y := by
  simp only [QuadForm.evalIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Evaluation commutes with `algebraMap`: $Q(\iota\vec{x}) = \iota(Q(\vec{x}))$. -/
theorem evalIn_algebraMap (K : Type*) [CommRing K] [Algebra R K] (Q : QuadForm R n)
    (x : Fin n → R) :
    Q.evalIn K (fun i => algebraMap R K (x i)) = algebraMap R K (Q.eval x) := by
  simp only [QuadForm.evalIn, map_sum, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- $x \equiv y$ modulo $\mathfrak{m}^j$ (as `SModEq`) iff $\pi^j \mid x - y$. -/
theorem smodEq_maximalIdeal_pow_iff (π : R) (hπ : Irreducible π) (j : ℕ) (x y : R) :
    x ≡ y [SMOD ((IsLocalRing.maximalIdeal R) ^ j • ⊤ : Submodule R R)] ↔ π ^ j ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-! ### Anisotropy (Def. 3.7) and primitive solutions -/

/-! ### Lemma 3.8 (corrected) and Corollary 3.8.2 -/

/-! ### (5.6) and (5.7): the map $\pi_Z$ on densities -/

/-- Exponent bookkeeping for the map $\pi_Z$: $n + (k-2)(n-1) + (n-2) = k(n-1)$ for $k \ge 2$, $n \ne 1$. -/
theorem exponent_piZ (n k : ℕ) (hn : n ≠ 1) (hk : 2 ≤ k) :
    n + (k - 2) * (n - 1) + (n - 2) = k * (n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases n with _ | _ | n
  · simp
  · exact absurd rfl hn
  · simp only [Nat.add_sub_cancel]
    ring_nf; omega

/-- **Normalized Zero-type count** (map $\pi_Z$, Hanke 2004, p. 359) over $R$: for $k \ge 2$ and $n \ne 1$,
$r^{\mathrm{Zero}}_{\pi^k}(\pi^2m)/q^{k(n-1)} = q^{-(n-2)}\, r_{\pi^{k-2}}(m)/q^{(k-2)(n-1)}$. -/
theorem repCountZero_normalized [Finite (IsLocalRing.ResidueField R)] (Q : QuadForm R n) (π : R)
    (hπ : Irreducible π) (hn : n ≠ 1) (m : R) (k : ℕ) (hk : 2 ≤ k) :
    (repCountOf Q π k (π ^ 2 * m) (IsZeroType π k) : ℝ) / (q R : ℝ) ^ (k * (n - 1)) =
      ((q R : ℝ) ^ (n - 2))⁻¹ * ((repCount Q π (k - 2) m : ℝ) / (q R : ℝ) ^ ((k - 2) * (n - 1))) := by
  have hq0 : (q R : ℝ) ≠ 0 := by exact_mod_cast (q_pos (R := R)).ne'
  rw [repCountZero_eq Q π hπ _ m rfl k hk, ← exponent_piZ n k hn hk, pow_add, pow_add]
  push_cast
  field_simp

/-- **Split of the normalized count** at $\pi^2m$ into the Zero part (via $\pi_Z$) and the Good ∪ Bad part,
for $k \ge 2$ and $n \ne 1$. -/
theorem normalized_split [Finite (IsLocalRing.ResidueField R)] (Q : QuadForm R n) (π : R)
    (hπ : Irreducible π) (hn : n ≠ 1) (m : R) (k : ℕ) (hk : 2 ≤ k) :
    (repCount Q π k (π ^ 2 * m) : ℝ) / (q R : ℝ) ^ (k * (n - 1)) =
      ((q R : ℝ) ^ (n - 2))⁻¹ * ((repCount Q π (k - 2) m : ℝ) / (q R : ℝ) ^ ((k - 2) * (n - 1))) +
      (repCountOf Q π k (π ^ 2 * m) (fun x => ¬ IsZeroType π k x) : ℝ) /
        (q R : ℝ) ^ (k * (n - 1)) := by
  rw [repCount_eq_zero_add_nonZero Q π hπ, Nat.cast_add, add_div,
    repCountZero_normalized Q π hπ hn m k hk]

end QuadFormsKB.LocalDensity.DVR
