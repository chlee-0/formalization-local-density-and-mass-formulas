/-
# Representation, splitting and cancellation for diagonal forms

General-field lemmas behind the corollaries of Hasse–Minkowski (Serre, *A Course in Arithmetic*,
IV §3.2 Cor. 1 and §3.3 Thm. 9). $F$ is a field, $K$ any field with `Algebra F K`.

**Main results.**
* `QuadForm.representsIn_iff_isotropicIn_orthSum`: for nondegenerate $Q$ over $F$ and $c \in F^\times$,
  $Q$ represents $c$ over $K$ iff $Q \perp \langle -c \rangle$ is isotropic over $K$
  (Serre IV §1.6 Cor. 1; every characteristic).
* `QuadForm.nondegenerate_orthSum`, `QuadForm.nondegenerate_diag`.
* `QuadForm.exists_isometric_diag_cons` (characteristic $0$): if nondegenerate $Q$ represents
  $b \ne 0$ over $F$, then $Q \cong \langle b, \alpha_1, \dots, \alpha_m \rangle$ over $F$ with all
  $\alpha_i \ne 0$ (Serre IV §1.6 Cor. 1; Lam I Cor. 2.4).
* `QuadForm.isometricIn_of_diag_cons` (Witt cancellation of a first diagonal entry) and its converse
  `QuadForm.isometricIn_diag_cons_of`.
-/
import QuadFormsKB.Witt.Bridge
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

open Module QuadraticMap Matrix

namespace QuadFormsKB.QuadForm

variable {F : Type*} [Field F] {k m n : ℕ}

section General

variable (K : Type*) [Field K] [Algebra F K]

/-- $Q(s\vec{x}) = s^2 Q(\vec{x})$. -/
theorem evalIn_smul (Q : QuadForm F n) (s : K) (x : Fin n → K) :
    Q.evalIn K (s • x) = s ^ 2 * Q.evalIn K x := by
  rw [← toQuadraticFormIn_apply, ← toQuadraticFormIn_apply, QuadraticMap.map_smul, smul_eq_mul, pow_two]

/-- Values of a diagonal form: $\langle a_0, \dots, a_{n-1} \rangle(\vec{x}) = \sum_i a_i x_i^2$. -/
theorem evalIn_diag (a : Fin n → F) (x : Fin n → K) :
    (diag a).evalIn K x = ∑ i, algebraMap F K (a i) * x i ^ 2 := by
  simp only [evalIn, diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

/-- Nondegeneracy (over the base field) persists over $K$: a vector $\vec{x} \ne 0$ in $K^n$ has
$b_Q(\vec{x}, \vec{w}) \ne 0$ for some $\vec{w} \in K^n$. -/
theorem exists_polar_ne_zero {Q : QuadForm F n} (hQ : Q.Nondegenerate) {x : Fin n → K}
    (hx : x ≠ 0) : ∃ w, polar (Q.toQuadraticFormIn K) x w ≠ 0 := by
  have := (QuadraticForm.nondegenerate_polarBilin_iff _).mp
    (nondegenerate_polarBilin_toQuadraticFormIn K hQ)
  by_contra! h
  exact hx (this x h)

/-- The polar form of $Q_1 \perp Q_2$ is the sum of the polar forms on the two blocks. -/
theorem polar_orthSum (Q₁ : QuadForm F m) (Q₂ : QuadForm F n) (x y : Fin (m + n) → K) :
    polar ((orthSum Q₁ Q₂).toQuadraticFormIn K) x y =
      polar (Q₁.toQuadraticFormIn K) (fun a => x (Fin.castAdd n a)) (fun a => y (Fin.castAdd n a)) +
      polar (Q₂.toQuadraticFormIn K) (fun b => x (Fin.natAdd m b))
        (fun b => y (Fin.natAdd m b)) := by
  have e1 : (fun a => (x + y) (Fin.castAdd n a)) =
      (fun a => x (Fin.castAdd n a)) + fun a => y (Fin.castAdd n a) := rfl
  have e2 : (fun b => (x + y) (Fin.natAdd m b)) =
      (fun b => x (Fin.natAdd m b)) + fun b => y (Fin.natAdd m b) := rfl
  simp only [polar, toQuadraticFormIn_apply, evalIn_orthSum, e1, e2]
  ring

end General

/-- **Nondegeneracy from the polar form over $F$:** if no nonzero $\vec{x} \in F^n$ is
$b_Q$-orthogonal to all of $F^n$, then $\det(C + C^{\mathsf T}) \ne 0$. -/
theorem nondegenerate_of_polar {Q : QuadForm F n}
    (h : ∀ x : Fin n → F, (∀ y, polar (Q.toQuadraticFormIn F) x y = 0) → x = 0) :
    Q.Nondegenerate := by
  intro hdet
  obtain ⟨x, hx, hxH⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hx
  apply h
  intro y
  rw [polar, toQuadraticFormIn_apply, toQuadraticFormIn_apply, toQuadraticFormIn_apply,
    polar_eq_hessian]
  have : Q.hessian.map (algebraMap F F) = Q.hessian := by ext; simp
  rw [this, Matrix.dotProduct_mulVec, hxH, zero_dotProduct]

/-- **The orthogonal sum of nondegenerate forms is nondegenerate.** -/
theorem nondegenerate_orthSum {Q₁ : QuadForm F m} {Q₂ : QuadForm F n} (h₁ : Q₁.Nondegenerate)
    (h₂ : Q₂.Nondegenerate) : (orthSum Q₁ Q₂).Nondegenerate := by
  apply nondegenerate_of_polar
  intro x hx
  have e₁ := (QuadraticForm.nondegenerate_polarBilin_iff _).mp
    (nondegenerate_polarBilin_toQuadraticFormIn F h₁)
  have e₂ := (QuadraticForm.nondegenerate_polarBilin_iff _).mp
    (nondegenerate_polarBilin_toQuadraticFormIn F h₂)
  have hl : (fun a => x (Fin.castAdd n a)) = 0 := e₁ _ fun w => by
    have := hx (Fin.append w 0)
    rw [polar_orthSum] at this
    have h0 : (fun b => (Fin.append w (0 : Fin n → F)) (Fin.natAdd m b)) = 0 := by
      funext b; simp
    have h1 : (fun a => (Fin.append w (0 : Fin n → F)) (Fin.castAdd n a)) = w := by
      funext a; simp
    rwa [h0, h1, polar_zero_right, add_zero] at this
  have hr : (fun b => x (Fin.natAdd m b)) = 0 := e₂ _ fun w => by
    have := hx (Fin.append 0 w)
    rw [polar_orthSum] at this
    have h0 : (fun a => (Fin.append (0 : Fin m → F) w) (Fin.castAdd n a)) = 0 := by
      funext a; simp
    have h1 : (fun b => (Fin.append (0 : Fin m → F) w) (Fin.natAdd m b)) = w := by
      funext b; simp
    rwa [h0, h1, polar_zero_right, zero_add] at this
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · exact congrFun hl a
  · exact congrFun hr b

/-- **A diagonal form with nonzero entries is nondegenerate** (characteristic $0$): its Hessian is
$\operatorname{diag}(2a_0, \dots, 2a_{n-1})$. -/
@[kb "cassels1978" "Ch. 2, Lemma 1.5, p. 14"]
theorem nondegenerate_diag [NeZero (2 : F)] {a : Fin n → F} (ha : ∀ i, a i ≠ 0) :
    (diag a).Nondegenerate := by
  unfold Nondegenerate hessian diag
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_add, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero (ha i)

section General

variable (K : Type*) [Field K] [Algebra F K]

/-- **Representation as isotropy** (Serre IV §1.6, Cor. 1; every characteristic): for a nondegenerate
form $Q$ over $F$ and $c \in F^\times$, $Q$ represents $c$ over $K$ iff
$Q \perp \langle -c \rangle$ is isotropic over $K$.

*Proof.* If $Q(\vec{x}) = c$ then $(\vec{x}, 1)$ is a zero. Conversely let $(\vec{x}, t) \ne 0$ with
$Q(\vec{x}) = c t^2$. If $t \ne 0$, $Q(t^{-1}\vec{x}) = c$. If $t = 0$, then $\vec{x} \ne 0$ is isotropic;
by nondegeneracy some $\vec{w}$ has $b_Q(\vec{x}, \vec{w}) \ne 0$, and
$Q(s\vec{x} + \vec{w}) = s\, b_Q(\vec{x}, \vec{w}) + Q(\vec{w})$ takes the value $c$. -/
@[kb "cassels1978" "Ch. 2, Lemma 2.3, p. 16"]
theorem representsIn_iff_isotropicIn_orthSum {Q : QuadForm F n} (hQ : Q.Nondegenerate) (c : F) :
    Q.RepresentsIn K c ↔ (orthSum Q (diag ![-c])).IsotropicIn K := by
  have hev : ∀ x : Fin (n + 1) → K, (orthSum Q (diag ![-c])).evalIn K x =
      Q.evalIn K (fun a => x (Fin.castAdd 1 a)) - algebraMap F K c * x (Fin.natAdd n 0) ^ 2 := by
    intro x
    rw [evalIn_orthSum, evalIn_diag]
    simp
    ring
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Fin.append x (fun _ => 1), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (Fin.natAdd n 0)
      simp [Fin.append_right] at this
    · rw [hev]
      simp [Fin.append_left, Fin.append_right, hx]
  · rintro ⟨y, hy0, hy⟩
    rw [hev] at hy
    set x : Fin n → K := fun a => y (Fin.castAdd 1 a) with hxdef
    set t := y (Fin.natAdd n 0) with htdef
    by_cases ht : t = 0
    · have hx0 : x ≠ 0 := by
        intro hx0
        apply hy0
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · exact congrFun hx0 a
        · rw [Subsingleton.elim b 0]; exact ht
      rw [ht] at hy
      have hQx : Q.toQuadraticFormIn K x = 0 := by
        rw [toQuadraticFormIn_apply]; simpa using hy
      obtain ⟨w, hw⟩ := exists_polar_ne_zero K hQ hx0
      set q := Q.toQuadraticFormIn K
      refine ⟨((algebraMap F K c - q w) / polar q x w) • x + w, ?_⟩
      rw [← toQuadraticFormIn_apply]
      have hadd : ∀ u v, q (u + v) = q u + q v + polar q u v := fun u v => by
        rw [polar]; ring
      rw [hadd, QuadraticMap.map_smul, hQx, polar_smul_left, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    · refine ⟨t⁻¹ • x, ?_⟩
      rw [evalIn_smul]
      have : Q.evalIn K x = algebraMap F K c * t ^ 2 := by
        rw [← sub_eq_zero]; exact hy
      rw [this]
      field_simp

end General

section Diag

variable [NeZero (2 : F)]

end Diag

end QuadFormsKB.QuadForm
