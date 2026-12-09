import LocalDensityMass.Invariants.PolynomialLeadingExponents
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Terminating unit-leading reduction over coefficient rings.
No field structure on the localized base is substituted. -/
noncomputable section
namespace LocalDensityMass.UnitLeadingNormalForms
open PolynomialLeadingExponents
variable {σ k T : Type*} [LinearOrder σ] [CommRing k] [CommRing T]

/-- Cancellation uses an inverse of the selected unit leading coefficient. -/
def cancel (p q : MvPolynomial σ k) (u : k) : MvPolynomial σ k :=
  p - MvPolynomial.monomial (ofLex (leading p) - ofLex (leading q))
    (p.coeff (ofLex (leading p)) * u) * q

/-- Exact cancellation over a ring, without dividing by arbitrary nonzero coefficients. -/
theorem cancel_coefficient {p q : MvPolynomial σ k} {u : k}
    (hu : q.coeff (ofLex (leading q)) * u = 1)
    (hdiv : ofLex (leading q) ≤ ofLex (leading p)) :
    (cancel p q u).coeff (ofLex (leading p)) = 0 := by
  have hd := tsub_add_cancel_of_le hdiv
  have hc := MvPolynomial.coeff_monomial_mul (ofLex (leading q))
    (ofLex (leading p) - ofLex (leading q)) (p.coeff (ofLex (leading p)) * u) q
  have hh : p.coeff (ofLex (leading p)) * u * q.coeff (ofLex (leading q)) =
      p.coeff (ofLex (leading p)) := by
    calc
      _ = p.coeff (ofLex (leading p)) * (q.coeff (ofLex (leading q)) * u) := by ring
      _ = _ := by rw [hu,mul_one]
  rw [hd,hh] at hc
  rw [cancel,MvPolynomial.coeff_sub,hc,sub_self]

/-- Each nonzero unit-cancelled remainder strictly decreases in the lex order. -/
theorem cancel_strict {p q : MvPolynomial σ k} {u : k}
    (hu : q.coeff (ofLex (leading q)) * u = 1)
    (hdiv : ofLex (leading q) ≤ ofLex (leading p)) (hr : cancel p q u ≠ 0) :
    leading (cancel p q u) < leading p := by
  classical
  let t := MvPolynomial.monomial (ofLex (leading p) - ofLex (leading q))
    (p.coeff (ofLex (leading p)) * u) * q
  have ht : ∀ d ∈ t.support, toLex d ≤ leading p := by
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ q hd)
    have had : a = ofLex (leading p) - ofLex (leading q) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    subst a
    have h := add_le_add_left (support_le q hb) (toLex (ofLex (leading p) - ofLex (leading q)))
    have hh : toLex (ofLex (leading p) - ofLex (leading q)) + leading q = leading p := by
      change toLex (ofLex (leading p) - ofLex (leading q) + ofLex (leading q)) = leading p
      rw [tsub_add_cancel_of_le hdiv]
      rfl
    exact (by simpa only [toLex_add, add_comm] using h :
      toLex (ofLex (leading p) - ofLex (leading q) + b) ≤
        toLex (ofLex (leading p) - ofLex (leading q)) + leading q).trans hh.le
  apply strict_of_cancel hr _ (cancel_coefficient hu hdiv)
  intro d hd
  by_cases hpd : p.coeff d = 0
  · have htd : t.coeff d ≠ 0 := by
      intro hz
      exact MvPolynomial.mem_support_iff.mp hd
        (by change (p-t).coeff d = 0; rw [MvPolynomial.coeff_sub,hpd,hz,sub_self])
    exact ht d (MvPolynomial.mem_support_iff.mpr htd)
  · exact support_le p (MvPolynomial.mem_support_iff.mpr hpd)

/-- Receiving evaluation is preserved by a true relation correction. -/
theorem cancel_eval (f : MvPolynomial σ k →+* T) (p q : MvPolynomial σ k) (u : k)
    (hq : f q = 0) : f (cancel p q u) = f p := by
  simp only [cancel,map_sub,map_mul,hq,mul_zero,sub_zero]

/-- Standard support relative to the entire generic initial set. -/
def Standard (U : Set (σ →₀ ℕ)) (p : MvPolynomial σ k) : Prop := ∀ d ∈ p.support, d ∉ U

/-- A unit-leading family with the initial-set cover gives standard representatives over the ring. -/
theorem normal_form [Finite σ] (U : Set (σ →₀ ℕ)) (f : MvPolynomial σ k →+* T)
    {ι : Type*} (Q : ι → MvPolynomial σ k)
    (hQ : ∀ i, IsUnit ((Q i).coeff (ofLex (leading (Q i)))) ∧ f (Q i) = 0)
    (hcover : ∀ d ∈ U, ∃ i, ofLex (leading (Q i)) ≤ d) (p : MvPolynomial σ k) :
    ∃ r, f r = f p ∧ Standard U r := by
  classical
  have hw : WellFounded (fun p q : MvPolynomial σ k => leading p < leading q) :=
    (wellFounded_lt (α := Lex (σ →₀ ℕ))).onFun
  induction p using hw.induction with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0,rfl,by simp [Standard]⟩
    by_cases hd : ofLex (leading p) ∈ U
    · obtain ⟨i,hdiv⟩ := hcover _ hd
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (hQ i).1
      have heval := cancel_eval f p (Q i) u (hQ i).2
      by_cases hz : cancel p (Q i) u = 0
      · exact ⟨0,by rw [← heval,hz],by simp [Standard]⟩
      obtain ⟨r,hr,hstd⟩ := ih _ (cancel_strict hu hdiv hz)
      exact ⟨r,hr.trans heval,hstd⟩
    · let t := MvPolynomial.monomial (ofLex (leading p)) (p.coeff (ofLex (leading p)))
      have hcancel : (p-t).coeff (ofLex (leading p)) = 0 := by
        simp [t,MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial]
      have hbound : ∀ d ∈ (p-t).support, toLex d ≤ leading p := by
        intro d he
        by_cases hpd : p.coeff d = 0
        · have htd : t.coeff d ≠ 0 := by
            intro ht
            exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_sub,hpd,ht,sub_self])
          have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset
            (MvPolynomial.mem_support_iff.mpr htd))
          exact hde ▸ le_rfl
        · exact support_le p (MvPolynomial.mem_support_iff.mpr hpd)
      have htstd : Standard U t := by
        intro d he
        have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        exact hde ▸ hd
      have hex : ∃ r, f r = f (p-t) ∧ Standard U r := by
        by_cases hz : p-t = 0
        · exact ⟨0,by rw [hz],by simp [Standard]⟩
        · exact ih _ (strict_of_cancel hz hbound hcancel)
      obtain ⟨r,hr,hstd⟩ := hex
      refine ⟨t+r,?_,?_⟩
      · rw [map_add,hr,map_sub]
        ring
      · intro d he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hdt | hdr
        · exact htstd d hdt
        · exact hstd d hdr

omit [LinearOrder σ] in
/-- Exact standard independence gives uniqueness of every receiving representative. -/
theorem unique (U : Set (σ →₀ ℕ)) (f : MvPolynomial σ k →+* T)
    (hind : ∀ p : MvPolynomial σ k, Standard U p → f p = 0 → p = 0)
    {p q : MvPolynomial σ k} (hp : Standard U p) (hq : Standard U q) (he : f p = f q) : p = q := by
  classical
  apply sub_eq_zero.mp
  apply hind _ _ (by rw [map_sub,he,sub_self])
  intro d hd
  by_cases hpd : p.coeff d = 0
  · have hqd : q.coeff d ≠ 0 := by
      intro hz
      exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_sub,hpd,hz,sub_self])
    exact hq d (MvPolynomial.mem_support_iff.mpr hqd)
  · exact hp d (MvPolynomial.mem_support_iff.mpr hpd)
end LocalDensityMass.UnitLeadingNormalForms
