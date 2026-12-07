/-
# The self-density $\beta_\pi(L, L)$ and the orthogonal group mod $\pi^k$
**Layer:** DVR, every residue characteristic.

**Defines** `DVR.orthMod Q π k`, the **orthogonal group of $Q$ mod $\pi^k$**: the $X \in \mathrm{GL}_n(R/\pi^k)$
with $Q \circ X = Q$ over $R/\pi^k$ (a subgroup, via `QuadForm.compMat_mul`).

**Proves**
* the composition laws $Q \circ 1 = Q$ and $(Q \circ X) \circ Y = Q \circ (XY)$ over any commutative ring
  (`QuadForm.compMat_one`, `QuadForm.compMat_mul`, via `QuadForm.eq_of_eval_eq`);
* for $k > d = \mathrm{ord}_\pi \det H_Q$, every self-representation mod $\pi^k$ is invertible, so
  $A_{\pi^k}(Q, Q) = |O(Q \bmod \pi^k)|$ (`repCountForm_self_eq_card_orthMod`);
* **existence of the self-density** for nondegenerate $Q$ and the stabilization
  $A_{\pi^{k+1}}(Q, Q) = q^{n(n-1)/2} A_{\pi^k}(Q, Q)$ for $k \ge 2d + 1$ (`repCountForm_self_succ`,
  `localDensityForm_self_eq`), hence $\beta_\pi(Q, Q) = |O(Q \bmod \pi^k)| / q^{k\,n(n-1)/2}$ for every $k \ge 2d+1$
  (`localDensityForm_self_eq_card`);
* when $H_Q$ is invertible mod $\pi$ (unimodular non-dyadic, or even unimodular dyadic):
  $\beta_\pi(Q, Q) = |O(\bar Q)| / q^{n(n-1)/2}$ with $\bar Q$ over the residue field (`localDensityForm_self_unimodular`);
* the rank-one closed form $\beta_\pi(\langle u\rangle, \langle u\rangle) = 2q^e$ for a unit $u$, $e = \mathrm{ord}_\pi 2$
  (`localDensityForm_self_unary`; so $= 2$ and Siegel's $\alpha = 1$ at non-dyadic primes).

*Closed forms* at unimodular non-dyadic primes, $|O_n(\mathbb F_q)|/q^{n(n-1)/2} = 2\prod_{i=1}^{m}(1 - q^{-2i})$ ($n = 2m+1$)
and $2(1 - \chi q^{-m})\prod_{i=1}^{m-1}(1 - q^{-2i})$ ($n = 2m$), are proved in `Tamagawa/OrthFq.lean`
(`DVR.localDensityForm_self_odd`, `DVR.localDensityForm_self_even`) by counting column by column (no Witt theorem).
**Depends on** `FormDensityStab.lean`, `DyadicBad.lean` (rank-one counts).
-/
import QuadFormsKB.LocalDensity.FormDensityStab
import QuadFormsKB.LocalDensity.DyadicBad

namespace QuadFormsKB

open Matrix

set_option linter.deprecated false

namespace QuadForm

variable {A : Type*} [CommRing A] {n r s : ℕ}

theorem eval_single (Q : QuadForm A n) (i : Fin n) : Q.eval (Pi.single i 1) = Q.coeff i i := by
  rw [eval_eq_dotProduct', mulVec_single_one, single_one_dotProduct]
  rfl

/-- **A form is determined by its values** over any commutative ring: $c_{ii} = Q(e_i)$ and
$c_{ij} = Q(e_i + e_j) - Q(e_i) - Q(e_j)$ for $i < j$. -/
theorem eq_of_eval_eq {Q₁ Q₂ : QuadForm A n} (h : ∀ x, Q₁.eval x = Q₂.eval x) : Q₁ = Q₂ := by
  apply ext_upper
  intro i j hij
  rcases hij.lt_or_eq with hlt | heq
  · have key : ∀ Q : QuadForm A n, Q.coeff i j =
        Q.eval (Pi.single i 1 + Pi.single j 1) - Q.eval (Pi.single i 1) - Q.eval (Pi.single j 1) := by
      intro Q
      rw [eval_polar, mulVec_single_one, single_one_dotProduct]
      have hz : Q.coeff j i = 0 := Q.upper (show id i < id j from hlt)
      simp [hessian, hz]
    rw [key Q₁, key Q₂, h, h, h]
  · subst heq
    rw [← eval_single, ← eval_single, h]

/-- $Q \circ 1 = Q$. -/
theorem compMat_one (Q : QuadForm A n) : Q.compMat (1 : Matrix (Fin n) (Fin n) A) = Q :=
  eq_of_eval_eq fun y => by rw [eval_compMat, one_mulVec]

/-- **$(Q \circ X) \circ Y = Q \circ (XY)$.** -/
theorem compMat_mul (Q : QuadForm A n) (X : Matrix (Fin n) (Fin r) A) (Y : Matrix (Fin r) (Fin s) A) :
    (Q.compMat X).compMat Y = Q.compMat (X * Y) :=
  eq_of_eval_eq fun y => by rw [eval_compMat, eval_compMat, eval_compMat, mulVec_mulVec]

end QuadForm

namespace LocalDensity.DVR

open QuadForm

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

/-- **The orthogonal group of $Q$ mod $\pi^k$**: $\{g \in \mathrm{GL}_n(R/\pi^k) : \bar Q \circ g = \bar Q\}$ with
$\bar Q$ the reduction of $Q$, i.e. the isometries of $L/\pi^k L$ for the lattice $L = R^n$ with form $Q$. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
def orthMod (Q : QuadForm R n) (π : R) (k : ℕ) : Subgroup (GL (Fin n) (R ⧸ Ideal.span {π ^ k})) where
  carrier := {g | (Q.map (Ideal.Quotient.mk _)).compMat g.val = Q.map (Ideal.Quotient.mk _)}
  mul_mem' {g h} hg hh := by
    show _ = _
    rw [Units.val_mul, ← compMat_mul, Set.mem_setOf_eq.mp hg, Set.mem_setOf_eq.mp hh]
  one_mem' := by
    show _ = _
    rw [Units.val_one, compMat_one]
  inv_mem' {g} hg := by
    show _ = _
    conv_lhs => rw [← Set.mem_setOf_eq.mp hg]
    rw [compMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, compMat_one]

/-- **Self-representations mod $\pi^k$ are invertible** once $k > d = \mathrm{ord}_\pi \det H_Q$: from
$X^{\mathsf T} \bar H X = \bar H$, $(\det X)^2 \det H \equiv \det H$, so $\det X$ is a unit. -/
theorem isUnit_det_of_compMat_eq (Q : QuadForm R n) (π : R) (hπ : Irreducible π) (d k : ℕ)
    (hd : π ^ d ∣ Q.hessian.det) (hd' : ¬ π ^ (d + 1) ∣ Q.hessian.det) (hdk : d < k)
    (X : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ k}))
    (hX : (Q.map (Ideal.Quotient.mk _)).compMat X = Q.map (Ideal.Quotient.mk _)) : IsUnit X.det := by
  have hπ0 := hπ.ne_zero
  have h1 := congrArg QuadForm.hessian hX
  rw [hessian_compMat, hessian_map] at h1
  have h2 := congrArg Matrix.det h1
  rw [det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
  obtain ⟨u, hu, huu⟩ := dvr_exact hπ hd hd'
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective X.det
  rw [← hy, ← map_mul, ← map_mul, hu, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
  have h3 : π ^ k ∣ π ^ d * (u * (y * y - 1)) := by
    rw [show π ^ d * (u * (y * y - 1)) = y * (π ^ d * u) * y - π ^ d * u by ring]; exact h2
  rw [show k = d + (k - d) by omega, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at h3
  have h4 : π ∣ u * (y * y - 1) := (dvd_pow_self π (by omega)).trans h3
  have h5 : π ∣ y * y - 1 := by
    rcases hπ.prime.dvd_or_dvd h4 with h | h
    · exact absurd h (dvr_not_dvd_of_isUnit hπ huu)
    · exact h
  have hy1 : IsUnit y := by
    apply dvr_isUnit_of_not_dvd hπ
    intro hpy
    apply hπ.not_isUnit
    have : π ∣ 1 := by
      have := dvd_sub (dvd_mul_of_dvd_left hpy y) h5
      simpa using this
    exact isUnit_of_dvd_one this
  rw [← hy]
  exact hy1.map _

/-- **$A_{\pi^k}(Q, Q) = |O(Q \bmod \pi^k)|$** for $k > \mathrm{ord}_\pi \det H_Q$. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem repCountForm_self_eq_card_orthMod (Q : QuadForm R n) (π : R) (hπ : Irreducible π) (d k : ℕ)
    (hd : π ^ d ∣ Q.hessian.det) (hd' : ¬ π ^ (d + 1) ∣ Q.hessian.det) (hdk : d < k) :
    repCountForm Q Q π k = Nat.card (orthMod Q π k) := by
  unfold repCountForm
  symm
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1.val, g.2⟩
      invFun := fun X =>
        ⟨Matrix.nonsingInvUnit X.1 (isUnit_det_of_compMat_eq Q π hπ d k hd hd' hdk X.1 X.2), X.2⟩
      left_inv := fun g => by
        apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun X => by
        apply Subtype.ext; rfl }

theorem self_exp (n : ℕ) : n * n - n * (n + 1) / 2 = n * (n - 1) / 2 := by
  have he := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h1 : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have h2 : n * n = n * (n - 1) + n := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [h1, h2]
  omega

section Self

variable [Finite (IsLocalRing.ResidueField R)]

/-- **The self-density** $\beta_\pi(Q, Q) = A_{\pi^k}(Q, Q)/q^{k\,n(n-1)/2}$ for every $k \ge 2d + 1$,
$\pi^d \,\|\, \det H_Q$ (Siegel's $\alpha_\pi(Q, Q)$ is half of this: `siegelDensity`). -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem localDensityForm_self_eq (Q : QuadForm R n) (π : R) (hπ : Irreducible π) (d : ℕ)
    (hd : π ^ d ∣ Q.hessian.det) (hd' : ¬ π ^ (d + 1) ∣ Q.hessian.det) (k : ℕ) (hk : 2 * d + 1 ≤ k) :
    localDensityForm Q Q π = (repCountForm Q Q π k : ℝ) / (q R : ℝ) ^ (k * (n * (n - 1) / 2)) := by
  rw [localDensityForm_eq Q Q π hπ d hd hd' le_rfl k hk, self_exp]

/-- **$\beta_\pi(Q, Q) = |O(Q \bmod \pi^k)| / q^{k\,n(n-1)/2}$** for every $k \ge 2d + 1$, $\pi^d \,\|\, \det H_Q$:
the self-density is the normalized order of the orthogonal group of $L/\pi^k L$. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem localDensityForm_self_eq_card (Q : QuadForm R n) (π : R) (hπ : Irreducible π) (d : ℕ)
    (hd : π ^ d ∣ Q.hessian.det) (hd' : ¬ π ^ (d + 1) ∣ Q.hessian.det) (k : ℕ) (hk : 2 * d + 1 ≤ k) :
    localDensityForm Q Q π = (Nat.card (orthMod Q π k) : ℝ) / (q R : ℝ) ^ (k * (n * (n - 1) / 2)) := by
  rw [localDensityForm_self_eq Q π hπ d hd hd' k hk,
    repCountForm_self_eq_card_orthMod Q π hπ d k hd hd' (by omega)]

/-- **Existence of the self-density** $\beta_\pi(Q, Q)$ for nondegenerate $Q$, at every prime. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem localDensityForm_self_eventually_eq (Q : QuadForm R n) (hQ : Q.Nondegenerate) (π : R)
    (hπ : Irreducible π) :
    ∀ᶠ k in Filter.atTop,
      (repCountForm Q Q π k : ℝ) / (q R : ℝ) ^ (k * (n * (n - 1) / 2)) = localDensityForm Q Q π := by
  have h := localDensityForm_eventually_eq Q Q hQ π hπ le_rfl
  simpa only [self_exp] using h

/-- **Unimodular case** ($H_Q$ invertible mod $\pi$): $\beta_\pi(Q, Q) = |O(\bar Q)|/q^{n(n-1)/2}$, $\bar Q = Q \bmod \pi$
over the residue field. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem localDensityForm_self_unimodular (Q : QuadForm R n) (π : R) (hπ : Irreducible π)
    (hQ : IsUnit Q.hessian.det) :
    localDensityForm Q Q π = (Nat.card (orthMod Q π 1) : ℝ) / (q R : ℝ) ^ (n * (n - 1) / 2) := by
  rw [localDensityForm_self_eq_card Q π hπ 0 (by simp) (by simpa using dvr_not_dvd_of_isUnit hπ hQ) 1
    le_rfl, one_mul]

theorem unary_eq_diag (u : R) : unary u = QuadForm.diag ![u] := by
  unfold unary; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl

/-- **Rank one:** $\beta_\pi(\langle u\rangle, \langle u\rangle) = 2q^e$ for a unit $u$, $e = \mathrm{ord}_\pi 2$ (the solutions of
$ux^2 \equiv u$ mod $\pi^{2e+1}$ are $x \equiv \pm 1 \bmod \pi^{e+1}$). At a non-dyadic prime $\beta = 2 = |O_1|$ and
Siegel's $\alpha_\pi(\langle u\rangle, \langle u\rangle) = 1$. -/
@[kb "kitaoka1993" "§5.6 [unverified]"]
theorem localDensityForm_self_unary (π : R) (hπ : Irreducible π) (e : ℕ)
    (he : π ^ e ∣ 2 ∧ ¬ π ^ (e + 1) ∣ 2) {u : R} (hu : IsUnit u) :
    localDensityForm (unary u) (unary u) π = 2 * (q R : ℝ) ^ e := by
  have hH : (unary u).hessian.det = 2 * u := by
    simp [hessian, unary, QuadForm.diag, Matrix.det_unique]; ring
  have hd : π ^ e ∣ (unary u).hessian.det := by rw [hH]; exact dvd_mul_of_dvd_left he.1 u
  have hd' : ¬ π ^ (e + 1) ∣ (unary u).hessian.det := by
    rw [hH, hu.dvd_mul_right]; exact he.2
  rw [localDensityForm_self_eq (unary u) π hπ e hd hd' (2 * e + 1) le_rfl, repCountForm_unary,
    unary_eq_diag]
  obtain ⟨v, hv2, hv⟩ := dvr_exact hπ he.1 he.2
  rw [repCount_unary_eq π hπ hv hv2 hu isUnit_one (by simp)]
  push_cast
  simp

end Self

end LocalDensity.DVR

end QuadFormsKB

namespace QuadFormsKB.Tamagawa

open QuadForm LocalDensity LocalDensity.DVR Matrix

set_option linter.unusedSectionVars false

/-! ### Fibres of a homomorphism of finite groups -/

/-- **Preimages under a homomorphism of finite groups:** $|\varphi^{-1}(T)| = |\ker\varphi|\cdot|T|$ for $T \subseteq \mathrm{im}\,\varphi$. -/
theorem card_fiber_eq_ker {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H) {t : H} (g : G) (hg : φ g = t) :
    Nat.card {x : G // φ x = t} = Nat.card φ.ker :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1 - g, by rw [AddMonoidHom.mem_ker, map_sub, x.2, hg, sub_self]⟩
      invFun := fun y => ⟨y.1 + g, by rw [map_add, (AddMonoidHom.mem_ker).mp y.2, zero_add, hg]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }

theorem card_preimage_eq {G H : Type*} [AddGroup G] [AddGroup H] [Finite G] (φ : G →+ H) (T : Set H)
    (hT : T ⊆ Set.range φ) : Nat.card (φ ⁻¹' T) = Nat.card φ.ker * Nat.card T := by
  classical
  have : Finite T := Finite.of_surjective (fun x : φ ⁻¹' T => (⟨φ x, x.2⟩ : T)) (fun t => by
    obtain ⟨g, hg⟩ := hT t.2
    exact ⟨⟨g, by simp [Set.mem_preimage, hg]⟩, Subtype.ext hg⟩)
  let _ : Fintype T := Fintype.ofFinite _
  let f : φ ⁻¹' T → T := fun x => ⟨φ x, x.2⟩
  have hfib : ∀ t : T, Nat.card {x // f x = t} = Nat.card φ.ker := by
    intro t
    obtain ⟨g, hg⟩ := hT t.2
    rw [← card_fiber_eq_ker φ g hg]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, by simp only [Set.mem_preimage, y.2]; exact t.2⟩, Subtype.ext y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-! ### Scaling by $\pi$ -/

section Scale

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {n : ℕ}

theorem eval_of_coeff_mul {A : Type*} [CommRing A] (c : A) {Q Q' : QuadForm A n}
    (hQ' : ∀ i j, Q'.coeff i j = c * Q.coeff i j) (x : Fin n → A) : Q'.eval x = c * Q.eval x := by
  simp only [QuadForm.eval, QuadForm.evalIn, Algebra.algebraMap_self, RingHom.id_apply, hQ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem compMat_coeff_of_coeff_mul {A : Type*} [CommRing A] (c : A) {Q Q' : QuadForm A n}
    (hQ' : ∀ i j, Q'.coeff i j = c * Q.coeff i j) {r : ℕ} (X : Matrix (Fin n) (Fin r) A) (i j : Fin r) :
    (Q'.compMat X).coeff i j = c * (Q.compMat X).coeff i j := by
  have hH : Q'.hessian = c • Q.hessian := by
    ext a b; simp [hessian, hQ']; ring
  rw [compMat_coeff, compMat_coeff, hH]
  split_ifs
  · exact eval_of_coeff_mul c hQ' _
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  · ring

theorem map_mk_eq_iff {a : R} {r : ℕ} (S S' : QuadForm R r) :
    S.map (Ideal.Quotient.mk (Ideal.span {a})) = S'.map (Ideal.Quotient.mk (Ideal.span {a})) ↔
      ∀ i j, a ∣ S.coeff i j - S'.coeff i j := by
  constructor
  · intro h i j
    have := congrArg (fun U : QuadForm _ r => U.coeff i j) h
    simp only [QuadForm.map, Matrix.map_apply] at this
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp this)
  · intro h
    ext i j
    simp only [QuadForm.map, Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j))

/-- **Counts for $\pi Q$:** $A_{\pi^{k+1}}(\pi Q, \pi Q) = q^{n^2}A_{\pi^k}(Q, Q)$ (the condition only sees $X \bmod \pi^k$). -/
theorem repCountForm_smul_pi [Finite (IsLocalRing.ResidueField R)] {π : R} (hπ : Irreducible π)
    {Q Q' : QuadForm R n} (hQ' : ∀ i j, Q'.coeff i j = π * Q.coeff i j) (k : ℕ) :
    repCountForm Q' Q' π (k + 1) = q R ^ (n * n) * repCountForm Q Q π k := by
  classical
  have := finite_quot_pow π hπ (k + 1)
  have := finite_quot_pow π hπ k
  have hle : Ideal.span {π ^ (k + 1)} ≤ Ideal.span {π ^ k} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ k))
  set ρ := Ideal.Quotient.factor hle with hρ
  set ρM : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ (k + 1)}) →+ Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ k}) :=
    ρ.mapMatrix.toAddMonoidHom with hρM
  have hsurj : Function.Surjective ρM := fun Y => by
    choose f hf using fun i j => Ideal.Quotient.factor_surjective hle (Y i j)
    exact ⟨Matrix.of f, by ext i j; exact hf i j⟩
  set S : Set (Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ k})) :=
    {Y | (Q.map (Ideal.Quotient.mk _)).compMat Y = Q.map (Ideal.Quotient.mk _)} with hS
  have key : ∀ X : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ (k + 1)}),
      (Q'.map (Ideal.Quotient.mk _)).compMat X = Q'.map (Ideal.Quotient.mk _) ↔ ρM X ∈ S := by
    intro X
    choose f hf using fun i j => Ideal.Quotient.mk_surjective (X i j)
    have hX : X = (Matrix.of f).map (Ideal.Quotient.mk _) := by ext i j; exact (hf i j).symm
    have hρX : ρM X = (Matrix.of f).map (Ideal.Quotient.mk _) := by
      rw [hX]; ext i j; simp [hρM, hρ, Ideal.Quotient.factor_mk]
    rw [hρX, hX, Set.mem_setOf_eq, map_compMat, map_compMat, map_mk_eq_iff, map_mk_eq_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [compMat_coeff_of_coeff_mul π hQ', hQ', ← mul_sub, pow_succ', mul_dvd_mul_iff_left hπ.ne_zero]
  unfold repCountForm
  rw [Nat.card_congr (Equiv.subtypeEquivRight key)]
  have h1 := card_preimage_eq ρM S (fun Y _ => hsurj Y)
  have h2 := card_preimage_eq ρM Set.univ (fun Y _ => hsurj Y)
  simp only [Set.preimage_univ, Nat.card_univ] at h2
  have hc : ∀ j, Nat.card (R ⧸ Ideal.span {π ^ j}) = q R ^ j := fun j => card_quot_pow π hπ j
  have hM : ∀ j, Nat.card (Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ j})) = q R ^ (j * (n * n)) := by
    intro j
    rw [show Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {π ^ j}) = (Fin n → Fin n → R ⧸ Ideal.span {π ^ j}) from rfl,
      Nat.card_fun, Nat.card_fun, hc, Nat.card_fin, ← pow_mul, ← pow_mul]
  rw [hM, hM] at h2
  have hker : Nat.card ρM.ker = q R ^ (n * n) := by
    have hq : 0 < q R ^ (k * (n * n)) := pow_pos q_pos _
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [← pow_add, show n * n + k * (n * n) = (k + 1) * (n * n) by ring, h2]
  change Nat.card (ρM ⁻¹' S) = _
  rw [h1, hker]
  rfl

/-- **$\beta_\pi(\pi Q, \pi Q) = q^{n(n+1)/2}\beta_\pi(Q, Q)$** for nondegenerate $Q$. -/
theorem localDensityForm_smul_pi [Finite (IsLocalRing.ResidueField R)] {π : R} (hπ : Irreducible π)
    {Q Q' : QuadForm R n} (hQ : Q.Nondegenerate) (hQ' : ∀ i j, Q'.coeff i j = π * Q.coeff i j) :
    localDensityForm Q' Q' π = (q R : ℝ) ^ (n * (n + 1) / 2) * localDensityForm Q Q π := by
  have hH : Q'.hessian = π • Q.hessian := by ext a b; simp [hessian, hQ']; ring
  have hQ'n : Q'.Nondegenerate := by
    rw [QuadForm.Nondegenerate, hH, det_smul]; exact mul_ne_zero (pow_ne_zero _ hπ.ne_zero) hQ
  have e1 := localDensityForm_eventually_eq Q' Q' hQ'n π hπ le_rfl
  have e2 := localDensityForm_eventually_eq Q Q hQ π hπ le_rfl
  obtain ⟨k, h1, h2⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually e1).and e2 |>.exists
  rw [← h1, ← h2, repCountForm_smul_pi hπ hQ' k]
  have hq : (0 : ℝ) < q R := by exact_mod_cast q_pos
  have hle : n * (n + 1) / 2 ≤ n * n := by
    have : n * (n + 1) / 2 ≤ n * (n + 1) / 2 + n * (n - 1) / 2 := Nat.le_add_right _ _
    have h3 : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      rw [← self_exp]; have : n * (n + 1) / 2 ≤ n * n := by
        rcases n with _ | n
        · simp
        · rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; nlinarith
      omega
    omega
  set e := n * n - n * (n + 1) / 2 with he
  have hsplit : n * n = e + n * (n + 1) / 2 := by omega
  push_cast
  rw [hsplit, pow_add, show (k + 1) * e = k * e + e by ring, pow_add]
  field_simp

end Scale

end QuadFormsKB.Tamagawa
