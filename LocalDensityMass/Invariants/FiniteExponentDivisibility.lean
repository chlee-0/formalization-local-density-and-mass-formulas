import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Defs

/-! Finite divisibility control for polynomial exponents.
This is support control, not a monomial order or a Groebner basis certificate. -/
noncomputable section
namespace LocalDensityMass.FiniteExponentDivisibility
variable (σ : Type*) [Finite σ]

/-- Derived from the available finite-function order equivalence and Pi order instance. -/
theorem partiallyWellOrdered (U : Set (σ →₀ ℕ)) : U.IsPWO := by
  letI : WellQuasiOrderedLE (σ →₀ ℕ) := Finsupp.orderIsoFunOnFinite.wellQuasiOrderedLE_iff.mpr inferInstance
  exact Set.isPWO_of_wellQuasiOrderedLE U

/-- Finite minimal exponents divide all members, including empty/zero exponent sets. -/
theorem finite_cover (U : Set (σ →₀ ℕ)) :
    ∃ s : Finset (σ →₀ ℕ), (∀ d ∈ s, d ∈ U) ∧ ∀ d ∈ U, ∃ e ∈ s, e ≤ d := by
  classical
  let M : Set (σ →₀ ℕ) := {d | Minimal (fun e => e ∈ U) d}
  have hM : M.Finite := (setOf_minimal_antichain (fun e => e ∈ U)).finite_of_partiallyWellOrderedOn
    (partiallyWellOrdered σ M)
  refine ⟨hM.toFinset,?_,?_⟩
  · intro d hd
    exact (hM.mem_toFinset.mp hd).1
  · intro d hd
    obtain ⟨e,hed,he⟩ := (partiallyWellOrdered σ U).exists_le_minimal hd
    exact ⟨e,hM.mem_toFinset.mpr he,hed⟩
end LocalDensityMass.FiniteExponentDivisibility

namespace LocalDensityMass.RelationCoefficientSupport
variable {σ k : Type*} [Finite σ] [CommRing k]

/-- Support of coefficients of the entire ideal, not chosen generator support only. -/
def degrees (I : Ideal (MvPolynomial σ k)) : Set (σ →₀ ℕ) :=
  {d | ∃ p ∈ I, p.coeff d ≠ 0}

omit [Finite σ] in
/-- Empty entire coefficient support is exactly the zero relation ideal. -/
theorem degrees_empty_iff (I : Ideal (MvPolynomial σ k)) : degrees I = ∅ ↔ I = ⊥ := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro p hp
    change p = 0
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_zero]
    by_contra hc
    have hd : d ∈ degrees I := ⟨p,hp,hc⟩
    rw [h] at hd
    exact hd
  · rintro rfl
    ext d
    simp [degrees]

omit [Finite σ] in
/-- Multiplying true ideal relations by the same monomial gives upward support closure. -/
theorem upward (I : Ideal (MvPolynomial σ k)) {d e : σ →₀ ℕ}
    (hd : d ∈ degrees I) (hde : d ≤ e) : e ∈ degrees I := by
  obtain ⟨p,hp,hc⟩ := hd
  refine ⟨MvPolynomial.monomial (e-d) 1 * p,I.mul_mem_left _ hp,?_⟩
  rw [← tsub_add_cancel_of_le hde,add_tsub_cancel_right,MvPolynomial.coeff_monomial_mul,one_mul]
  exact hc

/-- Finite relation directions divide every supported coefficient of every relation. -/
theorem witnesses (I : Ideal (MvPolynomial σ k)) :
    ∃ s : Finset (σ →₀ ℕ), ∃ p : s → MvPolynomial σ k,
      (∀ d : s, p d ∈ I ∧ (p d).coeff d.val ≠ 0) ∧
      ∀ q ∈ I, ∀ d, q.coeff d ≠ 0 → ∃ e : s, e.val ≤ d := by
  classical
  obtain ⟨s,hs,hcover⟩ := FiniteExponentDivisibility.finite_cover σ (degrees I)
  choose p hp hc using fun e : s => hs e.val e.property
  refine ⟨s,p,fun e => ⟨hp e,hc e⟩,?_⟩
  intro q hq d hd
  obtain ⟨e,he,hed⟩ := hcover d ⟨q,hq,hd⟩
  exact ⟨⟨e,he⟩,hed⟩
end LocalDensityMass.RelationCoefficientSupport
