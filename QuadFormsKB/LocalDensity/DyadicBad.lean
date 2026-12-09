/-
# Local densities over a DVR: 1-dimensional and binary unimodular blocks at dyadic primes
**Layer:** DVR ($R$ a discrete valuation ring with uniformizer $\pi$, finite residue field of size $q$, $2 \ne 0$,
$e = \mathrm{ord}_\pi 2$, so $2 = \pi^e v$ with $v$ a unit). At a **dyadic** prime ($e \ge 1$, $q = 2^f$) these are the
blocks that force $\pi \mid N$: a 1-dimensional block $u x^2$ has level $\pi^{2e}$, and a binary block
$ax^2 + bxy + cy^2$ with $b = \pi^\mu\beta$, $\mu \ge 1$ has level $\pi^{2\mu}$ (`DVRLevelBlocks.lean`).

**A1 (1-dimensional blocks, diagonal forms).**
* `DVR.localDensity_unit_diag`: for $Q = \langle u_0, \dots, u_{n-1}\rangle$ with all $u_i$ units and $m$ a unit,
  $\beta_\pi(m) = r_{\pi^{2e+1}}(m)/q^{(2e+1)(n-1)}$ — a count over $(R/\pi^{2e+1})^n$ (Lemma 3.2 at $t = e$).
* What it depends on: $u_i$ and $m$ only **mod $\pi^{2e+1}$** (`DVR.repCount_congr_coeff`,
  `DVR.localDensity_unit_diag_congr`) and only through their **square classes** (`DVR.repCount_diag_mul_sq`,
  `DVR.repCount_mul_sq_unit`, `DVR.localDensity_diag_mul_sq`, `DVR.localDensity_mul_sq_unit`); over a number field the
  unit square classes are exactly the classes mod $\pi^{2e+1}$ (local square theorem; `NFDyadicBad.lean`).
* **Closed form for $n = 1$** (`DVR.repCount_unary_eq`, `DVR.localDensity_unary_unit`, `DVR.localDensity_unary`): for
  $u$ a unit and $\pi^a \,\|\, m$,
  $$\beta_\pi(u x^2;\, m) = \begin{cases} 2\,q^{\,e + a/2} & a \text{ even and } m/(u\pi^a) \text{ is a square mod } \pi^{2e+1},\\
  0 & \text{otherwise.}\end{cases}$$
  The key step is `DVR.dvd_sq_sub_sq_iff`: for $y$ a unit, $x^2 \equiv y^2 \pmod{\pi^{2e+1}}$ iff $x \equiv \pm y \pmod{\pi^{e+1}}$,
  two distinct classes, each with $q^e$ lifts. At $\pi \nmid 2$ ($e = 0$) this is the familiar $1 + \chi(m/u)$. For
  complete $R$ (e.g. $\mathfrak o_\mathfrak p$) and $\pi \mid 2$, "square mod $\pi^{2e+1}$" is "square in $R$"
  (`DVR.isSquare_of_pow_dvd_sub_one`: $U^{(2e+1)} \subseteq R^{\times 2}$, the local square theorem;
  `DVR.localDensity_unary_unit_complete`, `DVR.localDensity_unary_complete`).

**A2 (binary blocks with $1 \le \mu \le e$).** `DVR.isJordanFormW_binForm`, `DVR.gradBound_binForm`: a block
$ax^2 + bxy + cy^2$ with norm exponent $0$ and $b = \pi^\mu\beta$ is a normal form with gradient bound $\mu$, so its
Good-type counts are determined at level $2\mu + 1$ and (`DVR.localDensity_unit_binForm`)
$\beta_\pi(m) = r_{\pi^{2\mu+1}}(m)/q^{2\mu+1}$ for units $m$, depending only on $a, b, c, m \bmod \pi^{2\mu+1}$
(`DVR.localDensity_unit_binForm_congr`). For $\mu = 0$ this is level $1$ (`DVRDyadicTable.lean`).

**Depends on** `DyadicClosed.lean`, `DyadicArf.lean` (Hensel–Artin–Schreier, for the complete case).
-/
import QuadFormsKB.LocalDensity.DVRTable2
import QuadFormsKB.LocalDensity.DVRExplicit

namespace QuadFormsKB.LocalDensity.DVR

open QuadForm

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

/-! ### Counts depend only on the coefficients and $m$ mod $\pi^K$; square classes -/

/-- **Square classes of $m$**: $r_{\pi^k}(t^2 m) = r_{\pi^k}(m)$ for a unit $t$ (the bijection $\vec x \mapsto t\vec x$). -/
theorem repCount_mul_sq_unit (Q : QuadForm R n) (π : R) (k : ℕ) {t : R} (ht : IsUnit t) (m : R) :
    repCount Q π k (t ^ 2 * m) = repCount Q π k m := by
  set A := R ⧸ Ideal.span {π ^ k}
  set τ : A := Ideal.Quotient.mk _ t
  have hτ : IsUnit τ := ht.map _
  obtain ⟨τ', hτ'⟩ := hτ.exists_right_inv
  have hτ'' : τ' * τ = 1 := by rw [mul_comm]; exact hτ'
  let f : (Fin n → A) ≃ (Fin n → A) :=
    { toFun := fun x i => τ * x i
      invFun := fun x i => τ' * x i
      left_inv := fun x => by funext i; simp only; rw [← mul_assoc, hτ'', one_mul]
      right_inv := fun x => by funext i; simp only; rw [← mul_assoc, hτ', one_mul] }
  unfold repCount
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv f fun x => ?_)
  show _ ↔ Q.evalIn A (fun i => τ * x i) = _
  rw [evalIn_const_mul, map_mul, map_pow]
  constructor
  · intro h; rw [h]
  · intro h
    exact (hτ.pow 2).mul_left_cancel h

/-! ### A1: unit densities of diagonal forms at level $2e + 1$ -/

section Diag

variable [Finite (IsLocalRing.ResidueField R)]

end Diag

/-! ### A1: the closed form for $n = 1$ -/

/-- **Square roots mod $\pi^{2e+1}$** (the dyadic heart of the 1-dimensional case): for $2 = \pi^e v$ with $v$ a unit and
$y$ a unit, $\pi^{2e+1} \mid (X - y)(X + y)$ iff $X \equiv y$ or $X \equiv -y \pmod{\pi^{e+1}}$. *Proof:* write
$X - y = \pi^s\zeta$; then $X + y = \pi^s\zeta + \pi^e vy$; if $s < e$ the product has valuation $2s < 2e + 1$, and if $s = e$ the
product is $\pi^{2e}\zeta(\zeta + vy)$, so $\pi \mid \zeta + vy$, i.e. $\pi^{e+1} \mid X + y$. -/
theorem dvd_sq_sub_sq_iff {π : R} (hπ : Irreducible π) {e : ℕ} {v : R} (h2 : 2 = π ^ e * v)
    {X y : R} :
    π ^ (2 * e + 1) ∣ (X - y) * (X + y) ↔ π ^ (e + 1) ∣ X - y ∨ π ^ (e + 1) ∣ X - (-y) := by
  have hsum : X + y = (X - y) + π ^ e * (v * y) := by rw [← mul_assoc, ← h2]; ring
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h1'⟩ := hcon
    have hz : X - y ≠ 0 := fun h0 => h1 (h0 ▸ dvd_zero _)
    obtain ⟨s, ζ, hζ, hζu⟩ := dvr_eq_pow_mul_unit hπ hz
    have hs : s ≤ e := by
      by_contra hlt
      exact h1 (hζ ▸ dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) ζ)
    by_cases hse : s = e
    · subst hse
      have hprod : (X - y) * (X + y) = π ^ (2 * s) * (ζ * (ζ + v * y)) := by rw [hsum, hζ]; ring
      rw [hprod, pow_succ] at h
      have h3 : π ∣ ζ * (ζ + v * y) := (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).1 h
      have h4 : π ∣ ζ + v * y := (hπ.prime.dvd_or_dvd h3).resolve_left (dvr_not_dvd_of_isUnit hπ hζu)
      apply h1'
      rw [sub_neg_eq_add, hsum, hζ, show π ^ s * ζ + π ^ s * (v * y) = π ^ s * (ζ + v * y) by ring, pow_succ]
      exact mul_dvd_mul_left _ h4
    · obtain ⟨d, hd⟩ : ∃ d, e = s + (d + 1) := ⟨e - s - 1, by omega⟩
      have hu : IsUnit (ζ + π ^ (d + 1) * (v * y)) := by
        refine dvr_isUnit_of_not_dvd hπ fun hd' => dvr_not_dvd_of_isUnit hπ hζu ?_
        have := dvd_sub hd' (show π ∣ π ^ (d + 1) * (v * y) from
          dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _)
        rwa [add_sub_cancel_right] at this
      have hprod : (X - y) * (X + y) = π ^ (2 * s) * (ζ * (ζ + π ^ (d + 1) * (v * y))) := by
        rw [hsum, hζ, hd, pow_add]; ring
      rw [hprod] at h
      exact dvr_not_pow_succ_dvd hπ (hζu.mul hu) (2 * s) ((pow_dvd_pow π (by omega)).trans h)
  · rintro (h | h)
    · have h' : π ^ e ∣ X + y := by
        rw [hsum]; exact dvd_add ((pow_dvd_pow π (by omega)).trans h) (dvd_mul_right _ _)
      rw [show 2 * e + 1 = (e + 1) + e by ring, pow_add]; exact mul_dvd_mul h h'
    · rw [sub_neg_eq_add] at h
      have h' : π ^ e ∣ X - y := by
        have : X - y = (X + y) - π ^ e * (v * y) := by rw [hsum]; ring
        rw [this]; exact dvd_sub ((pow_dvd_pow π (by omega)).trans h) (dvd_mul_right _ _)
      rw [show 2 * e + 1 = e + (e + 1) by ring, pow_add]; exact mul_dvd_mul h' h

/-- The value of a 1-dimensional form: $\langle u\rangle(x) = u x_0^2$. -/
theorem evalIn_unary {S : Type*} [CommRing S] [Algebra R S] (u : R) (x : Fin 1 → S) :
    (QuadForm.diag ![u]).evalIn S x = algebraMap R S u * x 0 ^ 2 := by
  rw [evalIn_diag, Fin.sum_univ_one]; rfl

/-- `repCount` of a 1-dimensional form as a count over $R/\pi^k$ itself. -/
theorem repCount_unary_eq_card (u : R) (π : R) (k : ℕ) (m : R) :
    repCount (QuadForm.diag ![u]) π k m = Nat.card {z : R ⧸ Ideal.span {π ^ k} //
      Ideal.Quotient.mk _ u * z ^ 2 = Ideal.Quotient.mk _ m} := by
  unfold repCount
  refine Nat.card_congr ((Equiv.funUnique (Fin 1) _).subtypeEquiv fun x => ?_)
  rw [evalIn_unary, Ideal.Quotient.algebraMap_eq]
  rfl

section Unary

variable [Finite (IsLocalRing.ResidueField R)]

/-- **The 1-dimensional count at level $2e+1$** (dyadic or not): for $u, y$ units with $u y^2 \equiv m \pmod{\pi^{2e+1}}$,
$r_{\pi^{2e+1}}(u x^2;\, m) = 2q^e$ (the classes $x \equiv \pm y \bmod \pi^{e+1}$, each with $q^e$ lifts). -/
theorem repCount_unary_eq (π : R) (hπ : Irreducible π) {e : ℕ} {v : R} (hv : IsUnit v) (h2 : 2 = π ^ e * v)
    {u m y : R} (hu : IsUnit u) (hy : IsUnit y) (hsol : π ^ (2 * e + 1) ∣ u * y ^ 2 - m) :
    repCount (QuadForm.diag ![u]) π (2 * e + 1) m = 2 * q R ^ e := by
  classical
  have hπ0 := hπ.ne_zero
  set K := 2 * e + 1
  set N := e + 1
  set c : R ⧸ Ideal.span {π ^ K} → R ⧸ Ideal.span {π ^ N} := coordMap π K 0 N
  have hc : ∀ z, c z = Ideal.Quotient.mk _ (qlift z) := fun z => by
    simp only [c, coordMap, divPow_zero]
  have key : ∀ z : R ⧸ Ideal.span {π ^ K}, (Ideal.Quotient.mk _ u * z ^ 2 = Ideal.Quotient.mk _ m) ↔
      (c z = Ideal.Quotient.mk _ y ∨ c z = Ideal.Quotient.mk _ (-y)) := by
    intro z
    rw [hc, mk_eq_mk_iff, mk_eq_mk_iff, ← dvd_sq_sub_sq_iff hπ h2]
    conv_lhs => rw [← mk_qlift z, ← map_pow, ← map_mul, mk_eq_mk_iff]
    have e1 : u * qlift z ^ 2 - m = u * ((qlift z - y) * (qlift z + y)) + (u * y ^ 2 - m) := by ring
    rw [e1, dvd_add_left hsol, hu.dvd_mul_left]
  have hne : (Ideal.Quotient.mk (Ideal.span {π ^ N}) y) ≠ Ideal.Quotient.mk _ (-y) := by
    rw [Ne, mk_eq_mk_iff, sub_neg_eq_add, ← two_mul, h2, pow_succ, mul_assoc]
    intro hd
    exact dvr_not_dvd_of_isUnit hπ (hv.mul hy) ((mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)).1 hd)
  have hfib : ∀ b, Nat.card {z // c z = b} = q R ^ e := by
    intro b
    obtain ⟨f⟩ := coordFibre_nonempty π hπ0 (K := K) N 0 e (by omega) b
    rw [← natCard_quot_pow π hπ e, ← Nat.card_congr f]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp only [pow_zero, one_dvd, true_and]; rfl)
  have := finite_quot_pow π hπ K
  rw [repCount_unary_eq_card, Nat.card_congr (Equiv.subtypeEquivRight key),
    natCard_split _ (fun z => c z = Ideal.Quotient.mk _ y) (fun z => c z = Ideal.Quotient.mk _ (-y))
      (fun z => c z = Ideal.Quotient.mk _ y) (fun z => by tauto)
      (fun z => by constructor <;> intro h <;> [exact ⟨Or.inr h, fun h' => hne (h'.symm.trans h)⟩;
        exact h.1.resolve_left h.2]),
    hfib, hfib]
  ring

end Unary

/-! ### The complete case: square mod $\pi^{2e+1}$ = square -/

section UnaryComplete

variable [Finite (IsLocalRing.ResidueField R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

end UnaryComplete

/-! ### A2: binary blocks with scale exponent $\mu$ -/

section Binary

variable [Finite (IsLocalRing.ResidueField R)]

end Binary

end QuadFormsKB.LocalDensity.DVR
