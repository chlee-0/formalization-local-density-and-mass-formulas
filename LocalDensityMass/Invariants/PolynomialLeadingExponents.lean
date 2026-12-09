import LocalDensityMass.Invariants.FiniteExponentDivisibility
import Mathlib.Data.Finsupp.WellFounded

/-! Finite-variable lexicographic leading exponents for the polynomial relations. The order is additive and well-founded, not coefficient
support divisibility. No outside-closure monomial-order module is imported. -/
noncomputable section
namespace LocalDensityMass.PolynomialLeadingExponents
variable {σ k : Type*} [LinearOrder σ] [CommRing k]

/-- Maximum in the lexicographic exponent order; zero polynomial has value zero. -/
def leading (p : MvPolynomial σ k) : Lex (σ →₀ ℕ) := by
  classical
  exact p.support.sup toLex

/-- Finite variables give genuine well-foundedness, including the empty variable set. -/
theorem wellFounded [Finite σ] : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
  (wellFounded_lt (α := Lex (σ →₀ ℕ))).onFun

/-- Strict order is preserved by the same exponent addition. -/
theorem add_strict {a b : σ →₀ ℕ} (h : toLex a < toLex b) (c : σ →₀ ℕ) :
    toLex (c+a) < toLex (c+b) :=
  by simpa only [toLex_add, add_comm] using add_lt_add_left h (toLex c)

/-- Every genuinely supported coefficient is at most the leading exponent. -/
theorem support_le (p : MvPolynomial σ k) {d : σ →₀ ℕ} (hd : d ∈ p.support) :
    toLex d ≤ leading p := by
  classical
  exact Finset.le_sup hd

/-- The maximum is itself genuinely supported for every nonzero polynomial. -/
theorem leading_mem {p : MvPolynomial σ k} (hp : p ≠ 0) :
    ofLex (leading p) ∈ p.support := by
  classical
  obtain ⟨d,hd,he⟩ := p.support.sup_mem_of_nonempty (MvPolynomial.support_nonempty.mpr hp)
    (f := toLex)
  have : d = ofLex (leading p) := congrArg ofLex he
  exact this ▸ hd

/-- The leading coefficient, not an arbitrary selected support coefficient, is nonzero. -/
theorem leading_coeff_ne_zero {p : MvPolynomial σ k} (hp : p ≠ 0) :
    p.coeff (ofLex (leading p)) ≠ 0 :=
  MvPolynomial.mem_support_iff.mp (leading_mem hp)

/-- Monomial multiplication shifts the leading exponent exactly. -/
theorem monomial_shift {p : MvPolynomial σ k} (hp : p ≠ 0) (c : σ →₀ ℕ) :
    leading (MvPolynomial.monomial c 1 * p) = toLex c + leading p := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    have hsub := MvPolynomial.support_mul (MvPolynomial.monomial c (1 : k)) p hd
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hsub
    have hac : a = c := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    subst a
    simpa only [toLex_add, add_comm] using add_le_add_left (support_le p hb) (toLex c)
  · have hc : (MvPolynomial.monomial c 1 * p).coeff (c + ofLex (leading p)) ≠ 0 := by
      rw [MvPolynomial.coeff_monomial_mul,one_mul]
      exact leading_coeff_ne_zero hp
    exact support_le _ (MvPolynomial.mem_support_iff.mpr hc)

/-- Nonzero scalar monomial shifts retain the same exact leading exponent over a domain. -/
theorem monomial_shift_coeff [IsDomain k] {p : MvPolynomial σ k} (hp : p ≠ 0)
    (c : σ →₀ ℕ) {a : k} (ha : a ≠ 0) :
    leading (MvPolynomial.monomial c a * p) = toLex c + leading p := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨b,hb,e,he,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ p hd)
    have hbc : b = c := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
    subst b
    simpa only [toLex_add, add_comm] using add_le_add_left (support_le p he) (toLex c)
  · have hc : (MvPolynomial.monomial c a * p).coeff (c + ofLex (leading p)) ≠ 0 := by
      rw [MvPolynomial.coeff_monomial_mul]
      exact mul_ne_zero ha (leading_coeff_ne_zero hp)
    exact support_le _ (MvPolynomial.mem_support_iff.mpr hc)

/-- Nonzero remainders with a cancelled maximal coefficient have strictly smaller leading exponent. -/
theorem strict_of_cancel {p r : MvPolynomial σ k} (hr : r ≠ 0)
    (hbound : ∀ d ∈ r.support, toLex d ≤ leading p)
    (hcancel : r.coeff (ofLex (leading p)) = 0) : leading r < leading p := by
  classical
  have hle : leading r ≤ leading p := Finset.sup_le hbound
  apply lt_of_le_of_ne hle
  intro heq
  exact leading_coeff_ne_zero hr (by rw [heq,hcancel])

/-- Leading exponents of all nonzero relations in the entire ideal. -/
def degrees (I : Ideal (MvPolynomial σ k)) : Set (σ →₀ ℕ) :=
  {d | ∃ p ∈ I, p ≠ 0 ∧ ofLex (leading p) = d}

/-- Empty leading set is exactly the zero ideal, including zero rings. -/
theorem degrees_empty_iff (I : Ideal (MvPolynomial σ k)) : degrees I = ∅ ↔ I = ⊥ := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro p hp
    change p = 0
    by_contra hn
    have hd : ofLex (leading p) ∈ degrees I := ⟨p,hp,hn,rfl⟩
    rw [h] at hd
    exact hd
  · rintro rfl
    ext d
    simp [degrees]

/-- Leading exponents, unlike arbitrary support directions, form the upward initial set. -/
theorem upward (I : Ideal (MvPolynomial σ k)) {d e : σ →₀ ℕ}
    (hd : d ∈ degrees I) (hde : d ≤ e) : e ∈ degrees I := by
  obtain ⟨p,hp,hn,hld⟩ := hd
  have hshift := monomial_shift hn (e-d)
  have hnonzero : MvPolynomial.monomial (e-d) 1 * p ≠ 0 := by
    intro hz
    have hc : (MvPolynomial.monomial (e-d) 1 * p).coeff ((e-d) + ofLex (leading p)) ≠ 0 := by
      rw [MvPolynomial.coeff_monomial_mul,one_mul]
      exact leading_coeff_ne_zero hn
    exact hc (by simp only [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  refine ⟨_,I.mul_mem_left _ hp,hnonzero,?_⟩
  have := congrArg ofLex hshift
  simpa [hld,tsub_add_cancel_of_le hde] using this

/-- Finite true leading-relation witnesses divide every relation's leading exponent. -/
theorem witnesses [Finite σ] (I : Ideal (MvPolynomial σ k)) :
    ∃ s : Finset (σ →₀ ℕ), ∃ p : s → MvPolynomial σ k,
      (∀ e : s, p e ∈ I ∧ p e ≠ 0 ∧ ofLex (leading (p e)) = e.val) ∧
      ∀ q ∈ I, q ≠ 0 → ∃ e : s, e.val ≤ ofLex (leading q) := by
  classical
  obtain ⟨s,hs,hcover⟩ := FiniteExponentDivisibility.finite_cover σ (degrees I)
  choose p hp hn hl using fun e : s => hs e.val e.property
  refine ⟨s,p,fun e => ⟨hp e,hn e,hl e⟩,?_⟩
  intro q hq hnq
  obtain ⟨e,he,hed⟩ := hcover (ofLex (leading q)) ⟨q,hq,hnq,rfl⟩
  exact ⟨⟨e,he⟩,hed⟩
end LocalDensityMass.PolynomialLeadingExponents
