import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-! Strict lower-degree resolutions of every pair of marked square reductions.
The index type may be infinite. This is the local overlap calculation, not a
confluence or normal-form theorem. Coefficient rings may be zero or nonreduced. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.SquareReductionOverlap
open MvPolynomial
universe u
variable {k I : Type u} [CommRing k]

def linearForm (a : I →₀ k) : MvPolynomial I k :=
  a.sum (fun j c => c • X j)

def relation (a : I → I →₀ k) (i : I) : MvPolynomial I k :=
  linearForm (a i) - X i ^ 2

theorem linearForm_degree (a : I →₀ k) : (linearForm a).totalDegree ≤ 1 := by
  classical
  apply totalDegree_finsetSum_le
  intro j hj
  apply (totalDegree_smul_le _ _).trans
  simpa only [X, Function.id_def, Finsupp.sum_single_index] using
    (totalDegree_monomial_le (Finsupp.single j 1) (1 : k))

theorem relation_degree (a : I → I →₀ k) (i : I) :
    (relation a i).totalDegree ≤ 2 := by
  have hx : (X i ^ 2 : MvPolynomial I k).totalDegree ≤ 2 := by
    simpa only [X_pow_eq_monomial, Function.id_def, Finsupp.sum_single_index] using
      (totalDegree_monomial_le (Finsupp.single i 2) (1 : k))
  have hn : (-(X i ^ 2) : MvPolynomial I k).totalDegree ≤ (X i ^ 2 : MvPolynomial I k).totalDegree := by
    simpa only [neg_one_smul] using
      (totalDegree_smul_le (-1 : k) (X i ^ 2 : MvPolynomial I k))
  unfold relation
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (max_le (le_trans (linearForm_degree _) (by omega))
    (hn.trans hx))

theorem monomial_square_degree (e : I →₀ ℕ) (c : k) (hc : c ≠ 0) (i : I) :
    (monomial e c * X i ^ 2).totalDegree = e.sum (fun _ n => n) + 2 := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, totalDegree_monomial _ hc]
  simp [Finsupp.sum_add_index']

/-- Replacing a marked square strictly lowers the total degree of a
nonzero monomial, even if its linear image introduces new indices. -/
theorem replacement_strict (a : I → I →₀ k) (e : I →₀ ℕ)
    (c : k) (hc : c ≠ 0) (i : I) :
    (monomial e c * linearForm (a i)).totalDegree <
      (monomial e c * X i ^ 2).totalDegree := by
  have h := (totalDegree_mul (monomial e c) (linearForm (a i))).trans
    (Nat.add_le_add (totalDegree_monomial_le e c) (linearForm_degree _))
  simp only [Function.id_def] at h
  rw [monomial_square_degree e c hc i]
  exact lt_of_le_of_lt h (by omega)

/-- Distinct reducible squares always have a common monomial factor.
No finiteness or closure assumption on the index type is used. -/
theorem exists_common_remainder (d : I →₀ ℕ) (i j : I) (hij : i ≠ j)
    (hi : 2 ≤ d i) (hj : 2 ≤ d j) :
    ∃ e : I →₀ ℕ, d = e + Finsupp.single i 2 + Finsupp.single j 2 := by
  classical
  have h : Finsupp.single i 2 + Finsupp.single j 2 ≤ d := by
    intro t
    by_cases hti : t = i
    · subst t
      simpa [Finsupp.single_apply, hij, Ne.symm hij] using hi
    by_cases htj : t = j
    · subst t
      simpa [Finsupp.single_apply, hij, Ne.symm hij] using hj
    simp [Finsupp.single_apply, hti, htj]
  refine ⟨d - (Finsupp.single i 2 + Finsupp.single j 2), ?_⟩
  rw [add_assoc, tsub_add_cancel_of_le h]

/-- Exact S-pair identity in the polynomial ring, BEFORE passing to a quotient. -/
theorem overlap_identity (a : I → I →₀ k) (q : MvPolynomial I k) (i j : I) :
    q * X j ^ 2 * relation a i - q * X i ^ 2 * relation a j =
      q * linearForm (a j) * relation a i - q * linearForm (a i) * relation a j := by
  unfold relation
  ring

/-- Both marked reductions have the same explicit second-stage polynomial. -/
theorem common_reduct (a : I → I →₀ k) (q : MvPolynomial I k) (i j : I) :
    (q * X j ^ 2 * linearForm (a i) - q * linearForm (a i) * linearForm (a j) =
      -(q * linearForm (a i) * relation a j)) ∧
    (q * X i ^ 2 * linearForm (a j) - q * linearForm (a i) * linearForm (a j) =
      -(q * linearForm (a j) * relation a i)) := by
  unfold relation
  constructor <;> ring

theorem overlap_bounds (a : I → I →₀ k) (q : MvPolynomial I k) (i j : I) :
    (q * linearForm (a j) * relation a i).totalDegree ≤ q.totalDegree + 3 ∧
    (q * linearForm (a i) * relation a j).totalDegree ≤ q.totalDegree + 3 ∧
    (q * linearForm (a i) * linearForm (a j)).totalDegree ≤ q.totalDegree + 2 := by
  have hb (s t : I) :
      (q * linearForm (a s) * relation a t).totalDegree ≤ q.totalDegree + 3 := by
    have h1 := totalDegree_mul q (linearForm (a s))
    have h2 := totalDegree_mul (q * linearForm (a s)) (relation a t)
    have h3 := linearForm_degree (a s)
    have h4 := relation_degree a t
    omega
  refine ⟨hb j i, hb i j, ?_⟩
  have h1 := totalDegree_mul q (linearForm (a i))
  have h2 := totalDegree_mul (q * linearForm (a i)) (linearForm (a j))
  have h3 := linearForm_degree (a i)
  have h4 := linearForm_degree (a j)
  omega

/-- The entire ambiguity is a sum of relation multiples of STRICTLY
smaller degree than the common nonzero monomial. This is not yet global confluence. -/
theorem overlap_strict (a : I → I →₀ k) (e : I →₀ ℕ) (c : k)
    (hc : c ≠ 0) (i j : I) :
    let q := monomial e c
    (q * X j ^ 2 * relation a i - q * X i ^ 2 * relation a j =
      q * linearForm (a j) * relation a i - q * linearForm (a i) * relation a j) ∧
    (q * linearForm (a j) * relation a i).totalDegree < (q * X i ^ 2 * X j ^ 2).totalDegree ∧
    (q * linearForm (a i) * relation a j).totalDegree < (q * X i ^ 2 * X j ^ 2).totalDegree := by
  dsimp only
  refine ⟨overlap_identity a _ i j, ?_, ?_⟩
  all_goals
    have hdeg : (monomial e c * X i ^ 2 * X j ^ 2).totalDegree =
        (monomial e c : MvPolynomial I k).totalDegree + 4 := by
      simp only [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [totalDegree_monomial _ hc, totalDegree_monomial _ hc]
      simp [Finsupp.sum_add_index', Nat.add_assoc]
    rw [hdeg]
  · exact lt_of_le_of_lt (overlap_bounds a _ i j).1 (by omega)
  · exact lt_of_le_of_lt (overlap_bounds a _ i j).2.1 (by omega)

end LocalDensityMass.SquareReductionOverlap
