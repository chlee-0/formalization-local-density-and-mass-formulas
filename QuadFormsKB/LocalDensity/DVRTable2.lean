/-
# Local densities over a DVR: explicit values at non-dyadic primes (Tables 1–2, (5.8)–(5.10))

**Layer:** DVR, at a **non-dyadic** prime: $R$ a DVR with uniformizer $\pi$, $\pi \nmid 2$, finite residue field
$\mathbb{F} = R/\pi$ of size $q$ (odd), and $Q = \langle a_0, \dots, a_{n-1}\rangle$ diagonal with all $a_i$ units ($\mathfrak{p} \nmid 2N$);
$\chi$ is the quadratic character of $\mathbb{F}$ (the symbol $(\frac{\cdot}{\mathfrak{p}})$ of the paper).
**Proves** Table 1 for all $n$ (p. 363; `DVR.card_diag_mod_pi`, over any finite field of odd characteristic:
`DVR.diagCountF_odd`, `DVR.diagCountF_even`), Remark 3.5.1 (p. 362; `DVR.isLocallyRepresentedAt_of_good`),
Remark 3.4.1(a) (p. 361; `DVR.localDensity_unit`), Table 2 (p. 370, with (5.9); `DVR.table2_odd_unit`,
`DVR.table2_even_unit`, `DVR.table2_ord_one`) and (5.10) (p. 371; `DVR.eq_5_10`); the local constant is
`DVR.localConstC` ((5.8), p. 370). These are the $\mathbb{Q}$ results of `Table2.lean` and `Explicit.lean` with
$p$ replaced by $q$ and the Legendre symbol by $\chi$; the proofs are the same character-sum computations over
$\mathbb{F}$ instead of $\mathbb{F}_p$. The paper states Table 1 only for $\mathfrak{p} \nmid 2N$ (at $\mathfrak{p} \mid 2$ it says the
counts "must be computed on a case-by-case basis"); the dyadic versions (for $\mathfrak{p} \nmid N$, i.e. even
unimodular forms with unit Hessian) are in `DVRDyadicTable.lean`.
**Depends on** `DVRExplicit.lean`.
-/
import QuadFormsKB.LocalDensity.DVR
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal

namespace QuadFormsKB.LocalDensity

/-- Split a tuple of length $m+2$ into its first two entries and the rest. -/
theorem fin_cons_cons_self_tail {α : Type*} {m : ℕ} (a : Fin (m + 2) → α) :
    a = Fin.cons (a 0) (Fin.cons (a 1) (Fin.tail (Fin.tail a)) : Fin (m + 1) → α) := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> rfl

end QuadFormsKB.LocalDensity

namespace QuadFormsKB.LocalDensity.DVR

open QuadForm

set_option linter.unusedSectionVars false

/-! ### Table 1 over a finite field of odd characteristic -/

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number (as an integer) of $\vec{x} \in \mathbb{F}^m$ with $\sum_i a_i x_i^2 = c$. -/
noncomputable def diagCountF {m : ℕ} (a : Fin m → F) (c : F) : ℤ :=
  ∑ x : Fin m → F, if ∑ i, a i * x i ^ 2 = c then 1 else 0

/-- Splitting off the first variable: $r_{a_0 \oplus a}(c) = \sum_y r_a(c - a_0 y^2)$. -/
theorem diagCountF_cons {m : ℕ} (a0 : F) (a : Fin m → F) (c : F) :
    diagCountF (Fin.cons a0 a : Fin (m + 1) → F) c = ∑ y : F, diagCountF a (c - a0 * y ^ 2) := by
  unfold diagCountF
  rw [← (Fin.consEquiv fun _ => F).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

/-- The counts sum to the number of vectors: $\sum_c r_a(c) = q^m$. -/
theorem sum_diagCountF {m : ℕ} (a : Fin m → F) :
    ∑ c : F, diagCountF a c = (Fintype.card F : ℤ) ^ m := by
  unfold diagCountF
  rw [Finset.sum_comm]
  simp

/-- Fibre sum over squares: $\sum_y f(y^2) = \sum_t (1 + \chi(t)) f(t)$. -/
theorem sum_sq_eq_sum_quadraticCharF (hF : ringChar F ≠ 2) (f : F → ℤ) :
    ∑ y : F, f (y ^ 2) = ∑ t : F, (1 + quadraticChar F t) * f t := by
  have h1 : ∀ y : F, f (y^2) = ∑ t : F, if y^2 = t then f t else 0 := by
    intro y; rw [Finset.sum_ite_eq]; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := quadraticChar_card_sqrts hF t
  rw [Set.toFinset_ofPred] at this
  rw [this]; ring

/-- $\sum_y \chi(A + B y^2) = (q-1)\chi(B)$ if $A = 0$, and $-\chi(B)$ otherwise ($B \ne 0$). -/
theorem sum_quadraticChar_add_mul_sqF (hF : ringChar F ≠ 2) (A B : F) (hB : B ≠ 0) :
    ∑ y : F, quadraticChar F (A + B * y^2) =
      if A = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F B else - quadraticChar F B := by
  have hlin : ∀ A B : F, B ≠ 0 → ∑ t : F, quadraticChar F (A + B * t) = 0 := by
    intro A B hB
    have hbij : Function.Bijective (fun t : F => A + B * t) := by
      rw [← Finite.injective_iff_bijective]
      intro x y h; simpa [hB] using h
    rw [Fintype.sum_bijective _ hbij _ (fun s => quadraticChar F s) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  have hJ : jacobiSum (quadraticChar F) (quadraticChar F) = - quadraticChar F (-1) := by
    have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rwa [(quadraticChar_isQuadratic F).inv] at this
  rw [sum_sq_eq_sum_quadraticCharF hF (fun s => (quadraticChar F) (A + B * s))]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, hlin A B hB, zero_add]
  have hm1 : (quadraticChar F) (-1) * (quadraticChar F) (-1) = 1 := by
    rw [← map_mul]; norm_num
  split_ifs with hA
  · subst hA
    have : ∀ t : F, (quadraticChar F) t * (quadraticChar F) (0 + B * t) =
        (quadraticChar F) B * (1 - if t = 0 then 1 else 0) := by
      intro t
      by_cases ht : t = 0
      · simp [ht, MulChar.map_zero]
      · simp only [ht, ite_false, sub_zero, mul_one, zero_add]
        rw [← map_mul, show t * (B * t) = B * t^2 by ring, map_mul, quadraticChar_sq_one' ht, mul_one]
    simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp; ring
  · have hbij : Function.Bijective (fun s : F => -A / B * s) := by
      rw [← Finite.injective_iff_bijective]
      intro x y h; simpa [hB, hA] using h
    rw [← Fintype.sum_bijective _ hbij (fun s => (quadraticChar F) (-A / B * s) *
      (quadraticChar F) (A + B * (-A / B * s))) _ (fun _ => rfl)]
    have : ∀ s : F, (quadraticChar F) (-A / B * s) * (quadraticChar F) (A + B * (-A / B * s)) =
        (quadraticChar F) (-B) * ((quadraticChar F) s * (quadraticChar F) (1 - s)) := by
      intro s
      rw [← map_mul, ← map_mul, ← map_mul]
      have : -A / B * s * (A + B * (-A / B * s)) = (A / B)^2 * (-B * (s * (1 - s))) := by
        field_simp; ring
      rw [this, map_mul, quadraticChar_sq_one' (div_ne_zero hA hB), one_mul]
    simp_rw [this, ← Finset.mul_sum]
    rw [← jacobiSum, hJ, show -B = -1 * B by ring, map_mul]
    linear_combination (- (quadraticChar F) B) * hm1

/-- One-variable count: $\#\{x : a x^2 = t\} = 1 + \chi(a t)$ for $a \ne 0$. -/
theorem sum_ite_mul_sq_eqF (hF : ringChar F ≠ 2) (a t : F) (ha : a ≠ 0) :
    ∑ x : F, (if a * x^2 = t then 1 else 0 : ℤ) = 1 + quadraticChar F (a * t) := by
  rw [sum_sq_eq_sum_quadraticCharF hF (fun s => if a * s = t then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  have : ∀ s : F, (a * s = t) ↔ s = t / a := by
    intro s; constructor
    · rintro rfl; field_simp
    · rintro rfl; field_simp
  simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [show a * t = a^2 * (t / a) by field_simp, map_mul, quadraticChar_sq_one' ha, one_mul]

/-- The binary counts of Table 1 over $\mathbb{F}$:
$\#\{b y^2 + c z^2 = r\} = q - \eta + q\,\eta\,[r = 0]$ with $\eta = \chi(-bc)$. -/
theorem binary_countF (hF : ringChar F ≠ 2) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) (r : F) :
    ∑ y : F, ∑ z : F, (if b * y^2 + c * z^2 = r then 1 else 0 : ℤ) =
      (Fintype.card F : ℤ) - quadraticChar F (-(b*c)) +
        (Fintype.card F : ℤ) * quadraticChar F (-(b*c)) * (if r = 0 then 1 else 0) := by
  have hA := fun a t ha => sum_ite_mul_sq_eqF (F := F) hF a t ha
  have : ∀ y : F, ∑ z : F, (if b * y^2 + c * z^2 = r then 1 else 0 : ℤ) =
      1 + (quadraticChar F) (c * r + (-(c * b)) * y^2) := by
    intro y
    have h2 : ∀ z : F, (b * y^2 + c * z^2 = r) ↔ c * z^2 = r - b * y^2 := by
      intro z; constructor <;> intro h <;> linear_combination h
    simp_rw [h2]
    rw [hA c _ hc]; ring_nf
  simp_rw [this, Finset.sum_add_distrib,
    sum_quadraticChar_add_mul_sqF hF _ _ (neg_ne_zero.mpr (mul_ne_zero hc hb))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_eq_zero, hc, false_or]
  rw [show -(c*b) = -(b*c) by ring]
  split_ifs <;> ring

/-- **Two-variable recursion:** $r_{a_0 \oplus a_1 \oplus a}(c) = (q - \eta) q^m + \eta\, q\, r_a(c)$,
$\eta = \chi(-a_0 a_1)$. -/
theorem diagCountF_cons_cons {m : ℕ} (hF : ringChar F ≠ 2) (a0 a1 : F) (h0 : a0 ≠ 0) (h1 : a1 ≠ 0)
    (a : Fin m → F) (c : F) :
    diagCountF (Fin.cons a0 (Fin.cons a1 a : Fin (m + 1) → F) : Fin (m + 2) → F) c =
      ((Fintype.card F : ℤ) - quadraticChar F (-(a0 * a1))) * (Fintype.card F : ℤ) ^ m +
        quadraticChar F (-(a0 * a1)) * (Fintype.card F : ℤ) * diagCountF a c := by
  simp_rw [diagCountF_cons]
  have hconv : ∀ y z : F, diagCountF a (c - a0 * y ^ 2 - a1 * z ^ 2) =
      ∑ t : F, (if a0 * y^2 + a1 * z^2 = t then 1 else 0 : ℤ) * diagCountF a (c - t) := by
    intro y z
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    congr 1; ring
  simp_rw [hconv]
  rw [show (∑ y : F, ∑ z : F, ∑ t : F,
      (if a0 * y^2 + a1 * z^2 = t then 1 else 0 : ℤ) * diagCountF a (c - t)) =
      ∑ t : F, (∑ y : F, ∑ z : F, (if a0 * y^2 + a1 * z^2 = t then 1 else 0 : ℤ)) *
        diagCountF a (c - t) by
    simp_rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm]
  simp_rw [binary_countF hF a0 a1 h0 h1]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  have htot : ∑ t : F, diagCountF a (c - t) = (Fintype.card F : ℤ) ^ m := by
    rw [← sum_diagCountF a]
    exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)
  rw [htot, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, sub_zero]
  ring

/-- No variables: $r_{\emptyset}(c) = [c = 0]$. -/
theorem diagCountF_zero (a : Fin 0 → F) (c : F) :
    diagCountF a c = if c = 0 then 1 else 0 := by
  simp [diagCountF, eq_comm]

/-- **Table 1 over $\mathbb{F}$, $n = 2k+1$ odd:** $r(c) = q^{2k} + \chi((-1)^k D)\, q^k \chi(c)$. -/
theorem diagCountF_odd (hF : ringChar F ≠ 2) (k : ℕ) :
    ∀ (m : ℕ), m = 2 * k + 1 → ∀ (a : Fin m → F), (∀ i, a i ≠ 0) → ∀ c : F,
      diagCountF a c = (Fintype.card F : ℤ) ^ (2 * k) +
        quadraticChar F ((-1) ^ k * ∏ i, a i) * (Fintype.card F : ℤ) ^ k * quadraticChar F c := by
  induction k with
  | zero =>
    intro m hm a ha c
    obtain rfl : m = 1 := by simpa using hm
    conv_lhs => rw [← Fin.cons_self_tail a]
    rw [diagCountF_cons]
    simp_rw [diagCountF_zero]
    have h2 : ∀ y : F, (c - a 0 * y ^ 2 = 0) ↔ a 0 * y ^ 2 = c := fun y => by
      constructor <;> intro h <;> linear_combination -h
    simp_rw [h2]
    rw [sum_ite_mul_sq_eqF hF _ _ (ha 0), map_mul]
    simp
  | succ k ih =>
    intro m hm a ha c
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨2 * k + 1, by omega⟩
    conv_lhs => rw [fin_cons_cons_self_tail a]
    rw [diagCountF_cons_cons hF _ _ (ha 0) (ha 1),
      ih m' (by omega) (Fin.tail (Fin.tail a)) (fun i => ha _) c]
    obtain rfl : m' = 2 * k + 1 := by omega
    have hprod : ∏ i, a i = a 0 * (a 1 * ∏ i, Fin.tail (Fin.tail a) i) := by
      conv_lhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    rw [hprod]
    have hχ : quadraticChar F ((-1) ^ (k + 1) * (a 0 * (a 1 * ∏ i, Fin.tail (Fin.tail a) i))) =
        quadraticChar F (-(a 0 * a 1)) *
          quadraticChar F ((-1) ^ k * ∏ i, Fin.tail (Fin.tail a) i) := by
      rw [← map_mul]; congr 1; ring
    rw [hχ]
    ring

/-- **Table 1 over $\mathbb{F}$, $n = 2k+2$ even:**
$r(c) = q^{2k+1} + \chi((-1)^{k+1} D)\, q^k (q[c = 0] - 1)$. -/
theorem diagCountF_even (hF : ringChar F ≠ 2) (k : ℕ) :
    ∀ (m : ℕ), m = 2 * k + 2 → ∀ (a : Fin m → F), (∀ i, a i ≠ 0) → ∀ c : F,
      diagCountF a c = (Fintype.card F : ℤ) ^ (2 * k + 1) +
        quadraticChar F ((-1) ^ (k + 1) * ∏ i, a i) * (Fintype.card F : ℤ) ^ k *
          ((Fintype.card F : ℤ) * (if c = 0 then 1 else 0) - 1) := by
  induction k with
  | zero =>
    intro m hm a ha c
    obtain rfl : m = 2 := by simpa using hm
    conv_lhs => rw [fin_cons_cons_self_tail a]
    rw [diagCountF_cons_cons hF _ _ (ha 0) (ha 1), diagCountF_zero, Fin.prod_univ_two]
    have : (-1) ^ (0 + 1) * (a 0 * a 1) = -(a 0 * a 1) := by ring
    rw [this]
    ring
  | succ k ih =>
    intro m hm a ha c
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨2 * k + 2, by omega⟩
    conv_lhs => rw [fin_cons_cons_self_tail a]
    rw [diagCountF_cons_cons hF _ _ (ha 0) (ha 1),
      ih m' (by omega) (Fin.tail (Fin.tail a)) (fun i => ha _) c]
    obtain rfl : m' = 2 * k + 2 := by omega
    have hprod : ∏ i, a i = a 0 * (a 1 * ∏ i, Fin.tail (Fin.tail a) i) := by
      conv_lhs => rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    rw [hprod]
    have hχ : quadraticChar F ((-1) ^ (k + 1 + 1) * (a 0 * (a 1 * ∏ i, Fin.tail (Fin.tail a) i))) =
        quadraticChar F (-(a 0 * a 1)) *
          quadraticChar F ((-1) ^ (k + 1) * ∏ i, Fin.tail (Fin.tail a) i) := by
      rw [← map_mul]; congr 1; ring
    rw [hχ]
    ring

end FiniteField

/-! ### From $R$ to the residue field -/

section NonDyadic

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

local notation "𝔽" => IsLocalRing.ResidueField R
local notation "res" => IsLocalRing.residue R

/-- $\pi \mid a$ iff $a \equiv 0$ in the residue field. -/
theorem residue_eq_zero_iff_dvd {π : R} (hπ : Irreducible π) (a : R) : res a = 0 ↔ π ∣ a := by
  rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]

/-- **Non-dyadic residue field:** if $\pi \nmid 2$ then $\mathrm{char}(R/\pi) \ne 2$. -/
theorem ringChar_residueField_ne_two {π : R} (hπ : Irreducible π) (h2 : ¬ π ∣ 2) :
    ringChar 𝔽 ≠ 2 := by
  intro h
  apply h2
  rw [← residue_eq_zero_iff_dvd hπ, map_ofNat]
  have := ringChar.Nat.cast_ringChar (R := 𝔽)
  rw [h] at this
  exact_mod_cast this

/-- At a non-dyadic prime, $q = \#R/\pi \ge 3$ (it is odd and $\ge 2$). -/
theorem three_le_q [Fintype 𝔽] {π : R} (hπ : Irreducible π) (h2 : ¬ π ∣ 2) : 3 ≤ q R := by
  have h1 := FiniteField.odd_card_of_char_ne_two (ringChar_residueField_ne_two hπ h2)
  have h3 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  rw [q, Nat.card_eq_fintype_card]
  omega

/-- $R/\pi^1 \cong R/\pi$, the residue field. -/
noncomputable def quotPiEquivResidue {π : R} (hπ : Irreducible π) :
    R ⧸ Ideal.span {π ^ 1} ≃+* 𝔽 :=
  Ideal.quotEquivOfEq (by rw [pow_one, hπ.maximalIdeal_eq])

/-- The value of a diagonal form: $\langle a \rangle(\vec{x}) = \sum_i a_i x_i^2$. -/
theorem evalIn_diag {S : Type*} [CommRing S] [Algebra R S] (a : Fin n → R) (x : Fin n → S) :
    (QuadForm.diag a).evalIn S x = ∑ i, algebraMap R S (a i) * x i ^ 2 := by
  simp only [QuadForm.evalIn, QuadForm.diag, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- `repCount` of a diagonal form mod $\pi$ is the residue-field count `diagCountF`. -/
theorem repCount_diag_one_eq [Fintype 𝔽] [DecidableEq 𝔽] (a : Fin n → R) {π : R}
    (hπ : Irreducible π) (c : R) :
    (repCount (QuadForm.diag a) π 1 c : ℤ) = diagCountF (fun i => res (a i)) (res c) := by
  set e := quotPiEquivResidue hπ
  let E : (Fin n → R ⧸ Ideal.span {π ^ 1}) ≃ (Fin n → 𝔽) := Equiv.piCongrRight fun _ => e.toEquiv
  have hval : ∀ x, (QuadForm.diag a).evalIn _ x = Ideal.Quotient.mk _ c ↔
      ∑ i, res (a i) * E x i ^ 2 = res c := by
    intro x
    rw [← e.injective.eq_iff, evalIn_diag, map_sum]
    simp only [map_mul, map_pow, Ideal.Quotient.algebraMap_eq]
    rfl
  unfold repCount
  rw [Nat.card_congr (E.subtypeEquiv (q := fun y => ∑ i, res (a i) * y i ^ 2 = res c) hval), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Nat.cast_sum]
  unfold diagCountF
  push_cast
  rfl

/-- **Table 1 for all $n$ over a DVR** (Hanke 2004, Table 1, p. 363, for $\mathfrak{p} \nmid 2N$, extended to all $n$;
Kitaoka Lemmas 1.3.1–1.3.2): for $\pi \nmid 2$, a diagonal form with all $a_i$ units, $n \ge 1$, $u$ a unit,
$q = \#R/\pi$, $D = \prod a_i$ and $\chi$ the quadratic character of $R/\pi$:
- $n$ even, $\chi_D = \chi((-1)^{n/2}D)$: $r_\pi(0) = q^{n-1} + \chi_D (q-1) q^{n/2-1}$ and $r_\pi(u) = q^{n-1} - \chi_D q^{n/2-1}$;
- $n$ odd: $r_\pi(0) = q^{n-1}$ and $r_\pi(u) = q^{n-1} + \chi((-1)^{(n-1)/2}Du)\, q^{(n-1)/2}$.
The $\mathbb{Q}$ version is `LocalDensity.card_diag_mod_p` ($q = p$, $\chi$ = Legendre symbol); $n \le 4$ is the
printed table. *Proof:* as over $\mathbb{F}_p$ (`diagCountF_odd`, `diagCountF_even`). -/
@[kb "hanke2004" "Table 1, p. 363 (all n)"]
theorem card_diag_mod_pi [Fintype 𝔽] [DecidableEq 𝔽] (a : Fin n → R) (π : R) (hπ : Irreducible π)
    (h2 : ¬ π ∣ 2) (ha : ∀ i, ¬ π ∣ a i) (hn : 1 ≤ n) (u : R) (hu : ¬ π ∣ u) :
    (Even n →
      (repCount (QuadForm.diag a) π 1 0 : ℤ) =
          (q R : ℤ) ^ (n - 1) + quadraticChar 𝔽 (res ((-1) ^ (n / 2) * ∏ i, a i)) *
            ((q R : ℤ) - 1) * (q R : ℤ) ^ (n / 2 - 1) ∧
      (repCount (QuadForm.diag a) π 1 u : ℤ) =
          (q R : ℤ) ^ (n - 1) - quadraticChar 𝔽 (res ((-1) ^ (n / 2) * ∏ i, a i)) *
            (q R : ℤ) ^ (n / 2 - 1)) ∧
    (Odd n →
      repCount (QuadForm.diag a) π 1 0 = q R ^ (n - 1) ∧
      (repCount (QuadForm.diag a) π 1 u : ℤ) =
          (q R : ℤ) ^ (n - 1) + quadraticChar 𝔽 (res ((-1) ^ ((n - 1) / 2) * (∏ i, a i) * u)) *
            (q R : ℤ) ^ ((n - 1) / 2)) := by
  have hF := ringChar_residueField_ne_two hπ h2
  have hq : (q R : ℤ) = Fintype.card 𝔽 := by rw [q, Nat.card_eq_fintype_card]
  have hne : ∀ t : R, ¬ π ∣ t → res t ≠ 0 := fun t ht h => ht ((residue_eq_zero_iff_dvd hπ t).1 h)
  have ha' : ∀ i, ((fun i => res (a i)) i) ≠ 0 := fun i => hne _ (ha i)
  have hu' := hne u hu
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by obtain ⟨j, hj⟩ := he; omega⟩
    have e1 : (2 * k + 2) / 2 = k + 1 := by omega
    have e2 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [e1, e2, Nat.add_sub_cancel, repCount_diag_one_eq a hπ, repCount_diag_one_eq a hπ,
      diagCountF_even hF k _ rfl _ ha', diagCountF_even hF k _ rfl _ ha', hq]
    simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_zero, ↓reduceIte, hu']
    constructor <;> ring
  · obtain ⟨k, rfl⟩ := ho
    have e1 : (2 * k + 1 - 1) / 2 = k := by omega
    have e2 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e1, e2]
    have h0 := diagCountF_odd hF k _ rfl _ ha' (res 0)
    have h1 := diagCountF_odd hF k _ rfl _ ha' (res u)
    rw [← repCount_diag_one_eq a hπ, ← hq] at h0 h1
    refine ⟨?_, ?_⟩
    · simp only [map_zero, MulChar.map_zero, mul_zero, add_zero] at h0
      exact_mod_cast h0
    · rw [h1]
      simp only [map_mul, map_pow, map_neg, map_one, map_prod]
      ring

/-! ### Table 2 and (5.10) -/

end NonDyadic

end QuadFormsKB.LocalDensity.DVR
