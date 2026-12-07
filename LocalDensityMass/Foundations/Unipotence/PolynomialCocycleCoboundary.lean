import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleDiagonal

/-! Finite degree recursion constructs a polynomial
coboundary for a normalized symmetric zero-diagonal cocycle at2=0. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v
variable {R : Type u} [CommRing R]

theorem line_expand {τ : Type v} (x : MvPolynomial τ R) (g : LineRing (R := R)) :
    line x (expand 2 g) = line (x^2) g := by
  unfold line
  rw [aeval_expand]
  apply AlgHom.congr_fun
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem expand_line {τ : Type v} (x : MvPolynomial τ R) (g : LineRing (R := R)) :
    expand 2 (line x g) = line (expand 2 x) g := by
  change expand 2 (bind₁ (fun _ : Fin 1 => x) g) = _
  rw [expand_bind₁] <;> rfl

theorem coboundary_expand (h2 : (2 : R) = 0) (g : LineRing (R := R)) :
    coboundary (expand 2 g) = expand 2 (coboundary g) := by
  have he : (X 0 + X 1 : PairRing (R := R))^2 = X 0^2+X 1^2 :=
    square_add (two_zero h2) _ _
  simp only [coboundary,_root_.map_sub,line_expand,expand_line,map_add,expand_X,he]

theorem coboundary_add (g h : LineRing (R := R)) :
    coboundary (g+h) = coboundary g + coboundary h := by
  simp only [coboundary,map_add]
  ring

/-- Finite recursion proves the whole cocycle is a normalized polynomial
coboundary.No zero row,degree bound,cohomology,classification or splitting
certificate is supplied.No Field/Domain/Reduced/perfect/nonzero premise. -/
theorem exists_normalized_coboundary (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) (hd : diagonal p = 0) :
    ∃ g : LineRing (R := R), coboundary g = p ∧ line (0 : LineRing (R := R)) g = 0 := by
  suffices H : ∀ n, ∀ f : PairRing (R := R), f.totalDegree = n →
      defect f = 0 → swap f = f → leftZero f = 0 → rightZero f = 0 → diagonal f = 0 →
      ∃ g : LineRing (R := R), coboundary g = f ∧ line (0 : LineRing (R := R)) g = 0 by
    exact H p.totalDegree p rfl hc hs hl hr hd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn hfc hfs hfl hfr hfd
    by_cases hz : f.totalDegree = 0
    · have hf := normalized_degree_zero f hfr hz
      refine ⟨0,?_,?_⟩
      · rw [hf]
        simp [coboundary]
      · simp
    · have hpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hz
      obtain ⟨q,he,hqc,hqs,hql,hqr,hqd,hqdeg⟩ :=
        smaller_zero_diagonal h2 f hfc hfs hfl hfr hfd hpos
      obtain ⟨g,hg,hg0⟩ := ih q.totalDegree (by omega) q rfl hqc hqs hql hqr hqd
      refine ⟨rowCorrection f + expand 2 g,?_,?_⟩
      · rw [coboundary_add,coboundary_expand h2,hg]
        exact he.symm
      · simp only [map_add,correction_at_zero,line_expand,zero_pow (by decide : 2 ≠ 0),hg0,add_zero]
/-- A FINITE coefficient list constructs the Witt terms by variable
squaring, without taking coefficient roots or receiving a normal form. -/
def wittFamily : List R → PairRing (R := R)
  | [] => 0
  | a :: as => C a * X 0 * X 1 + expand 2 (wittFamily as)

/-- Finite degree recursion constructs a polynomial coboundary plus
a finite Witt family for every normalized symmetric cocycle.The list
may have trailing zeros;uniqueness of lists is not asserted. -/
theorem exists_finite_witt_decomposition (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) :
    ∃ g : LineRing (R := R), ∃ as : List R,
      p = coboundary g + wittFamily as ∧ line (0 : LineRing (R := R)) g = 0 := by
  suffices H : ∀ n, ∀ f : PairRing (R := R), f.totalDegree = n →
      defect f = 0 → swap f = f → leftZero f = 0 → rightZero f = 0 →
      ∃ g : LineRing (R := R), ∃ as : List R,
        f = coboundary g + wittFamily as ∧ line (0 : LineRing (R := R)) g = 0 by
    exact H p.totalDegree p rfl hc hs hl hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn hfc hfs hfl hfr
    by_cases hz : f.totalDegree = 0
    · have hf := normalized_degree_zero f hfr hz
      refine ⟨0,[],?_,?_⟩
      · rw [hf]
        simp [coboundary,wittFamily]
      · simp
    · have hpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hz
      obtain ⟨q,he,hqc,hqs,hql,hqr,hqdeg⟩ :=
        smaller_after_row_removal h2 f hfc hfs hfl hfr hpos
      obtain ⟨g,as,hg,hg0⟩ := ih q.totalDegree (by omega) q rfl hqc hqs hql hqr
      refine ⟨rowCorrection f + expand 2 g,
        f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) :: as,?_,?_⟩
      · rw [coboundary_add,coboundary_expand h2]
        rw [hg,map_add,rowScalar_coefficient] at he
        simp only [wittFamily]
        linear_combination he
      · simp only [map_add,correction_at_zero,line_expand,zero_pow (by decide : 2 ≠ 0),hg0,add_zero]
end LocalDensityMass.PolynomialCocycleHalving
