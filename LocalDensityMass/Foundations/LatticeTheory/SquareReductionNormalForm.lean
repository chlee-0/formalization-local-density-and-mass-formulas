import LocalDensityMass.Foundations.GroupSchemes.SquareReductionOverlap

/-! Recursive monomial normalization for the square-to-linear relations.
The recursion may introduce new variables. Only total exponent decreases.
Every marked square has the same result, over any commutative coefficient ring.
No finite stable set, confluence certificate, or independence input is used. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.SquareReductionNormalForm
open MvPolynomial
universe u
variable {k I : Type u} [CommRing k]

def weight (d : I →₀ ℕ) : ℕ := d.sum (fun _ n => n)

theorem weight_add (d e : I →₀ ℕ) : weight (d + e) = weight d + weight e := by
  classical
  simp [weight, Finsupp.sum_add_index']

theorem weight_single (i : I) (n : ℕ) : weight (Finsupp.single i n) = n := by
  classical
  simp [weight]

theorem square_split (d : I →₀ ℕ) (i : I) (hi : 2 ≤ d i) :
    d - Finsupp.single i 2 + Finsupp.single i 2 = d := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases h : j = i
  · subst j; simpa using hi
  · simp [Finsupp.single_apply, h]

theorem child_lt (d : I →₀ ℕ) (i : I) (hi : 2 ≤ d i) (j : I) :
    weight (d - Finsupp.single i 2 + Finsupp.single j 1) < weight d := by
  have h := congrArg weight (square_split d i hi)
  rw [weight_add, weight_single] at h
  rw [weight_add, weight_single]
  omega

/-- A choice is made only to define the recursion. `normal_square` proves
that every other possible marked square gives exactly the same polynomial. -/
def normal (a : I → I →₀ k) (d : I →₀ ℕ) : MvPolynomial I k := by
  classical
  exact if h : ∃ i, 2 ≤ d i then
    (a h.choose).sum (fun j c => c • normal a
      (d - Finsupp.single h.choose 2 + Finsupp.single j 1))
  else monomial d 1
termination_by weight d
decreasing_by exact child_lt _ _ h.choose_spec _

theorem normal_squarefree (a : I → I →₀ k) (d : I →₀ ℕ)
    (hd : ∀ i, d i < 2) : normal a d = monomial d 1 := by
  rw [normal, dif_neg]
  rintro ⟨i, hi⟩
  exact (Nat.not_le_of_lt (hd i)) hi

/-- Whole double coefficient sums commute, including vanishing coefficients. -/
theorem sum_comm (a b : I →₀ k) (v : I → I → MvPolynomial I k) :
    a.sum (fun i c => c • b.sum (fun j t => t • v i j)) =
      b.sum (fun j t => t • a.sum (fun i c => c • v i j)) := by
  classical
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]

/-- Every marked square, rather than only the one selected by the recursion,
has the same recursively normalized result. The proof resolves distinct-square
overlaps by strict exponent induction and the same whole double coefficient sum. -/
theorem normal_square (a : I → I →₀ k) (d : I →₀ ℕ) (i : I) (hi : 2 ≤ d i) :
    normal a d = (a i).sum (fun j c => c • normal a
      (d - Finsupp.single i 2 + Finsupp.single j 1)) := by
  classical
  induction hn : weight d using Nat.strong_induction_on generalizing d i with
  | ind n ih =>
    have hex : ∃ j, 2 ≤ d j := ⟨i, hi⟩
    let j := hex.choose
    have hj : 2 ≤ d j := hex.choose_spec
    have chosen : normal a d = (a j).sum (fun t c => c • normal a
        (d - Finsupp.single j 2 + Finsupp.single t 1)) := by
      rw [normal, dif_pos hex]
    by_cases hij : i = j
    · simpa [hij] using chosen
    obtain ⟨e, he⟩ := SquareReductionOverlap.exists_common_remainder d i j hij hi hj
    have di : d - Finsupp.single i 2 = e + Finsupp.single j 2 := by
      rw [he]
      simp only [add_right_comm e (Finsupp.single i 2), add_tsub_cancel_right]
    have dj : d - Finsupp.single j 2 = e + Finsupp.single i 2 := by
      rw [he, add_tsub_cancel_right]
    have step (s t : I) (hs : 2 ≤ d s) (ht : 2 ≤ d t)
        (est : d - Finsupp.single s 2 = e + Finsupp.single t 2) (l : I) :
        normal a (d - Finsupp.single s 2 + Finsupp.single l 1) =
          (a t).sum (fun v c => c • normal a
            (e + Finsupp.single l 1 + Finsupp.single v 1)) := by
      have hlt : weight (d - Finsupp.single s 2 + Finsupp.single l 1) < n := by
        rw [← hn]
        exact child_lt d s hs l
      have hmark : 2 ≤ ((d - Finsupp.single s 2 + Finsupp.single l 1 : I →₀ ℕ) t) := by
        rw [est]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [ih _ hlt _ t hmark rfl, est]
      simp only [add_right_comm e (Finsupp.single t 2), add_tsub_cancel_right]
    rw [chosen]
    simp_rw [step j i hj hi dj, step i j hi hj di]
    rw [sum_comm]
    apply Finsupp.sum_congr
    intro l hl
    apply congrArg (fun z : MvPolynomial I k => (a i) l • z)
    apply Finsupp.sum_congr
    intro v hv
    rw [add_right_comm e]

theorem normal_square_add (a : I → I →₀ k) (e : I →₀ ℕ) (i : I) :
    normal a (e + Finsupp.single i 2) =
      (a i).sum (fun j c => c • normal a (e + Finsupp.single j 1)) := by
  have hi : 2 ≤ ((e + Finsupp.single i 2 : I →₀ ℕ) i) := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  simpa only [add_tsub_cancel_right] using normal_square a _ i hi

/-- Any recursion satisfying all square relations and the squarefree
base equation is this very function. This is a uniqueness theorem, not an input. -/
theorem normal_unique (a : I → I →₀ k) (v : (I →₀ ℕ) → MvPolynomial I k)
    (hbase : ∀ d, (∀ i, d i < 2) → v d = monomial d 1)
    (hsquare : ∀ e i, v (e + Finsupp.single i 2) =
      (a i).sum (fun j c => c • v (e + Finsupp.single j 1))) : v = normal a := by
  classical
  funext d
  induction hn : weight d using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : ∃ i, 2 ≤ d i
    · obtain ⟨i, hi⟩ := hd
      have split := square_split d i hi
      rw [normal_square a d i hi]
      conv_lhs => rw [← split, hsquare]
      apply Finsupp.sum_congr
      intro j hj
      apply congrArg (fun z : MvPolynomial I k => (a i) j • z)
      apply ih _ _ _ rfl
      rw [← hn]
      exact child_lt d i hi j
    · have hf : ∀ i, d i < 2 := by
        intro i
        exact Nat.lt_of_not_ge (fun hi => hd ⟨i, hi⟩)
      rw [hbase d hf, normal_squarefree a d hf]

end LocalDensityMass.SquareReductionNormalForm
