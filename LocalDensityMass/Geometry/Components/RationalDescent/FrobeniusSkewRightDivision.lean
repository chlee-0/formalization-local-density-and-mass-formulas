import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewDegree
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel

/-! Right division f=q*g+r and principal left ideals in the same skew ring. No perfectness or commutative polynomial-ring instance. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewRightDivision
open FrobeniusSkewDegree
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u
variable {k : Type u} [Field k] [CharP k 2]

/-- Leading cancellation term. The denominator includes the twist. -/
def cancelTerm (f g : SkewPolynomial k) : SkewPolynomial k :=
  SkewPolynomial.monomial (natDegree f - natDegree g)
    (leadingCoeff f / (leadingCoeff g)^(2^(natDegree f - natDegree g)))

theorem cancelTerm_top (f g : SkewPolynomial k) (hg : g ≠ 0)
    (hle : natDegree g ≤ natDegree f) :
    SkewPolynomial.coeff (cancelTerm f g * g) (natDegree f) = leadingCoeff f := by
  have h := coeff_monomial_mul g (natDegree f-natDegree g) (natDegree g)
    (leadingCoeff f / (leadingCoeff g)^(2^(natDegree f-natDegree g)))
  rw [Nat.sub_add_cancel hle] at h
  exact h.trans (div_mul_cancel₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero hg)))

theorem cancelTerm_high (f g : SkewPolynomial k) (hle : natDegree g ≤ natDegree f)
    (i : ℕ) (hi : natDegree f < i) :
    SkewPolynomial.coeff (cancelTerm f g * g) i = 0 := by
  apply coeff_monomial_mul_zero_of_lt
  omega

theorem cancelTerm_lowers (f g : SkewPolynomial k) (hg : g ≠ 0)
    (hle : natDegree g ≤ natDegree f) :
    f-cancelTerm f g*g = 0 ∨ natDegree (f-cancelTerm f g*g) < natDegree f := by
  by_cases hz : f-cancelTerm f g*g = 0
  · exact Or.inl hz
  · right
    have hb : natDegree (f-cancelTerm f g*g) ≤ natDegree f := by
      apply natDegree_le_of_high_coeff_zero
      intro i hi
      rw [SkewPolynomial.coeff_sub,coeff_eq_zero_of_lt hi,cancelTerm_high f g hle i hi,sub_self]
    have hc : SkewPolynomial.coeff (f-cancelTerm f g*g) (natDegree f) = 0 := by
      rw [SkewPolynomial.coeff_sub,cancelTerm_top f g hg hle]
      exact sub_self _
    apply lt_of_le_of_ne hb
    intro he
    exact leadingCoeff_ne_zero hz (by simpa only [leadingCoeff,he] using hc)

/-- Right division EXISTS by strict descent of the degree. -/
theorem right_division_exists (f g : SkewPolynomial k) (hg : g ≠ 0) :
    ∃ q r : SkewPolynomial k, f=q*g+r ∧ (r=0 ∨ natDegree r < natDegree g) := by
  suffices h : ∀ n : ℕ, ∀ f : SkewPolynomial k, natDegree f = n →
      ∃ q r : SkewPolynomial k, f=q*g+r ∧ (r=0 ∨ natDegree r < natDegree g) from
    h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfn
    by_cases hf : f=0
    · exact ⟨0,0,by simp [hf],Or.inl rfl⟩
    by_cases hlt : natDegree f < natDegree g
    · exact ⟨0,f,by simp,Or.inr hlt⟩
    have hle : natDegree g ≤ natDegree f := Nat.le_of_not_gt hlt
    let t := cancelTerm f g
    rcases cancelTerm_lowers f g hg hle with hz | hd
    · refine ⟨t,0,?_,Or.inl rfl⟩
      exact (sub_eq_zero.mp hz).trans (add_zero _).symm
    · have hd' : natDegree (f-t*g) < n := by simpa only [t,hfn] using hd
      obtain ⟨q,r,hr,hbound⟩ := ih _ hd' (f-t*g) rfl
      refine ⟨t+q,r,?_,hbound⟩
      calc
        f = (f-t*g)+t*g := (sub_add_cancel _ _).symm
        _ = (q*g+r)+t*g := by rw [hr]
        _ = (t+q)*g+r := by rw [add_mul]; abel

/-- Both quotient and remainder are unique with the right orientation. -/
theorem right_division_unique (g : SkewPolynomial k) (hg : g ≠ 0)
    (q₁ r₁ q₂ r₂ : SkewPolynomial k)
    (he : q₁*g+r₁ = q₂*g+r₂)
    (h₁ : r₁=0 ∨ natDegree r₁ < natDegree g)
    (h₂ : r₂=0 ∨ natDegree r₂ < natDegree g) : q₁=q₂ ∧ r₁=r₂ := by
  have hd : (q₁-q₂)*g = r₂-r₁ := by
    rw [sub_mul]
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact he.trans (add_comm _ _)
  have hq : q₁=q₂ := by
    by_contra hq
    have hne : q₁-q₂ ≠ 0 := sub_ne_zero.mpr hq
    let i := natDegree (q₁-q₂)+natDegree g
    have hzero (r : SkewPolynomial k) (hr : r=0 ∨ natDegree r < natDegree g) :
        SkewPolynomial.coeff r i = 0 := by
      rcases hr with rfl | hr
      · rfl
      · apply coeff_eq_zero_of_lt
        dsimp [i]
        omega
    have hn : SkewPolynomial.coeff ((q₁-q₂)*g) i ≠ 0 := by
      rw [coeff_mul_top]
      exact _root_.mul_ne_zero (leadingCoeff_ne_zero hne) (pow_ne_zero _ (leadingCoeff_ne_zero hg))
    rw [hd,SkewPolynomial.coeff_sub,hzero r₂ h₂,hzero r₁ h₁,sub_self] at hn
    exact hn rfl
  refine ⟨hq,?_⟩
  rw [hq] at he
  exact add_left_cancel he

theorem right_division (f g : SkewPolynomial k) (hg : g ≠ 0) :
    ∃! qr : SkewPolynomial k × SkewPolynomial k,
      f=qr.1*g+qr.2 ∧ (qr.2=0 ∨ natDegree qr.2 < natDegree g) := by
  obtain ⟨q,r,he,hb⟩ := right_division_exists f g hg
  refine ⟨⟨q,r⟩,⟨he,hb⟩,?_⟩
  rintro ⟨q',r'⟩ ⟨he',hb'⟩
  have h := right_division_unique g hg q' r' q r (he'.symm.trans he) hb' hb
  exact Prod.ext h.1 h.2

/-- Every left ideal has an internally chosen single generator. -/
theorem left_ideal_generator (I : Ideal (SkewPolynomial k)) :
    ∃ g : SkewPolynomial k, ∀ f, f ∈ I ↔ ∃ q, f=q*g := by
  classical
  by_cases hI : I=⊥
  · subst I
    exact ⟨0,by intro f; simp⟩
  have hx : ∃ f : SkewPolynomial k, f ∈ I ∧ f ≠ 0 := by
    by_contra h
    apply hI
    apply le_antisymm ?_ _root_.bot_le
    intro f hf
    have hz : f=0 := by
      by_contra hf0
      exact h ⟨f,hf,hf0⟩
    simpa only [hz] using (⊥ : Ideal (SkewPolynomial k)).zero_mem
  have hex : ∃ n : ℕ, ∃ g : SkewPolynomial k, g ∈ I ∧ g ≠ 0 ∧ natDegree g=n := by
    obtain ⟨g,hg,hg0⟩ := hx
    exact ⟨natDegree g,g,hg,hg0,rfl⟩
  obtain ⟨g,hg,hg0,hdeg⟩ := Nat.find_spec hex
  refine ⟨g,?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨q,r,he,hb⟩ := right_division_exists f g hg0
    have hr : r ∈ I := by
      have hmul : q*g ∈ I := I.smul_mem q hg
      have hz : r=f-q*g := by rw [he]; abel
      rw [hz]
      exact I.sub_mem hf hmul
    have hr0 : r=0 := by
      rcases hb with hr0 | hlt
      · exact hr0
      · by_contra hr0
        have hmin := Nat.find_min' hex ⟨r,hr,hr0,rfl⟩
        omega
    exact ⟨q,by simpa only [hr0,add_zero] using he⟩
  · rintro ⟨q,rfl⟩
    exact I.smul_mem q hg

/-- Mathlib IsPrincipalIdealRing means left ideals,even for this
noncommutative ring. No EuclideanDomain or commutative instance is inserted. -/
def principalLeftIdealRing : IsPrincipalIdealRing (SkewPolynomial k) where
  principal I := by
    obtain ⟨g,hg⟩ := left_ideal_generator I
    refine ⟨g,?_⟩
    ext f
    rw [Ideal.mem_span_singleton']
    constructor
    · intro hf
      obtain ⟨q,hq⟩ := (hg f).mp hf
      exact ⟨q,hq.symm⟩
    · rintro ⟨q,hq⟩
      exact (hg f).mpr ⟨q,hq.symm⟩

end LocalDensityMass.FrobeniusSkewRightDivision
