import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewRightDivision
import Mathlib.FieldTheory.Perfect

/-! Opposite division f=g*q+r over a perfect field, for the same skew
product. The inverse Frobenius is constructed, not a cancellation certificate. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewLeftDivision
open FrobeniusSkewDegree
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u
variable {k : Type u} [Field k] [CharP k 2]

/-- Right monomial coefficient retains the twist by the left index. -/
theorem coeff_mul_monomial (g : SkewPolynomial k) (j n : ℕ) (a : k) :
    SkewPolynomial.coeff (g * SkewPolynomial.monomial n a) (j+n) =
      SkewPolynomial.coeff g j * a^(2^j) := by
  change (g * SkewMonoidAlgebra.single (Multiplicative.ofAdd n) a).coeff
      (Multiplicative.ofAdd (j+n)) = _
  exact SkewMonoidAlgebra.coeff_mul_single_aux g
    (x := Multiplicative.ofAdd n) (y := Multiplicative.ofAdd j)
    (z := Multiplicative.ofAdd (j+n)) (fun z => by
      change z.toAdd+n=j+n ↔ z.toAdd=j
      omega)

theorem coeff_mul_monomial_zero_of_lt (g : SkewPolynomial k) (n i : ℕ) (a : k)
    (hi : natDegree g+n < i) :
    SkewPolynomial.coeff (g*SkewPolynomial.monomial n a) i = 0 := by
  have hn : n ≤ i := by omega
  have he : i=(i-n)+n := by omega
  rw [he,coeff_mul_monomial,coeff_eq_zero_of_lt (by omega),zero_mul]

variable [PerfectRing k 2]

/-- Inverse iterate is the coefficient needed on the right of g. -/
def rootCoefficient (g : SkewPolynomial k) (c : k) : k :=
  (iterateFrobeniusEquiv k 2 (natDegree g)).symm c

theorem rootCoefficient_pow (g : SkewPolynomial k) (c : k) :
    (rootCoefficient g c)^(2^natDegree g) = c :=
  (iterateFrobeniusEquiv k 2 (natDegree g)).apply_symm_apply c

def cancelTerm (f g : SkewPolynomial k) : SkewPolynomial k :=
  SkewPolynomial.monomial (natDegree f-natDegree g)
    (rootCoefficient g (leadingCoeff f/leadingCoeff g))

theorem cancelTerm_top (f g : SkewPolynomial k) (hg : g ≠ 0)
    (hle : natDegree g ≤ natDegree f) :
    SkewPolynomial.coeff (g*cancelTerm f g) (natDegree f) = leadingCoeff f := by
  have h := coeff_mul_monomial g (natDegree g) (natDegree f-natDegree g)
    (rootCoefficient g (leadingCoeff f/leadingCoeff g))
  rw [Nat.add_sub_of_le hle,rootCoefficient_pow] at h
  exact h.trans (mul_div_cancel₀ _ (leadingCoeff_ne_zero hg))

theorem cancelTerm_high (f g : SkewPolynomial k) (hle : natDegree g ≤ natDegree f)
    (i : ℕ) (hi : natDegree f < i) :
    SkewPolynomial.coeff (g*cancelTerm f g) i = 0 := by
  apply coeff_mul_monomial_zero_of_lt
  omega

theorem cancelTerm_lowers (f g : SkewPolynomial k) (hg : g ≠ 0)
    (hle : natDegree g ≤ natDegree f) :
    f-g*cancelTerm f g=0 ∨ natDegree (f-g*cancelTerm f g) < natDegree f := by
  by_cases hz : f-g*cancelTerm f g=0
  · exact Or.inl hz
  · right
    have hb : natDegree (f-g*cancelTerm f g) ≤ natDegree f := by
      apply natDegree_le_of_high_coeff_zero
      intro i hi
      rw [SkewPolynomial.coeff_sub,coeff_eq_zero_of_lt hi,cancelTerm_high f g hle i hi,sub_self]
    have hc : SkewPolynomial.coeff (f-g*cancelTerm f g) (natDegree f) = 0 := by
      rw [SkewPolynomial.coeff_sub,cancelTerm_top f g hg hle]
      exact sub_self _
    apply lt_of_le_of_ne hb
    intro he
    exact leadingCoeff_ne_zero hz (by simpa only [leadingCoeff,he] using hc)

/-- Left division by degree descent;zero/constant divisors retained. -/
theorem left_division_exists (f g : SkewPolynomial k) (hg : g ≠ 0) :
    ∃ q r : SkewPolynomial k, f=g*q+r ∧ (r=0 ∨ natDegree r < natDegree g) := by
  suffices h : ∀ n : ℕ, ∀ f : SkewPolynomial k, natDegree f=n →
      ∃ q r : SkewPolynomial k, f=g*q+r ∧ (r=0 ∨ natDegree r < natDegree g) from h _ f rfl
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
    · have hd' : natDegree (f-g*t) < n := by simpa only [t,hfn] using hd
      obtain ⟨q,r,hr,hbound⟩ := ih _ hd' (f-g*t) rfl
      refine ⟨t+q,r,?_,hbound⟩
      calc
        f = (f-g*t)+g*t := (sub_add_cancel _ _).symm
        _ = (g*q+r)+g*t := by rw [hr]
        _ = g*(t+q)+r := by rw [mul_add]; abel

/-- Both terms are unique with the left orientation. -/
theorem left_division_unique (g : SkewPolynomial k) (hg : g ≠ 0)
    (q₁ r₁ q₂ r₂ : SkewPolynomial k) (he : g*q₁+r₁=g*q₂+r₂)
    (h₁ : r₁=0 ∨ natDegree r₁ < natDegree g)
    (h₂ : r₂=0 ∨ natDegree r₂ < natDegree g) : q₁=q₂ ∧ r₁=r₂ := by
  have hd : g*(q₁-q₂)=r₂-r₁ := by
    rw [mul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact he.trans (add_comm _ _)
  have hq : q₁=q₂ := by
    by_contra hq
    have hne : q₁-q₂ ≠ 0 := sub_ne_zero.mpr hq
    let i := natDegree g+natDegree (q₁-q₂)
    have hzero (r : SkewPolynomial k) (hr : r=0 ∨ natDegree r < natDegree g) :
        SkewPolynomial.coeff r i=0 := by
      rcases hr with rfl | hr
      · rfl
      · apply coeff_eq_zero_of_lt
        dsimp [i]
        omega
    have hn : SkewPolynomial.coeff (g*(q₁-q₂)) i ≠ 0 := by
      rw [coeff_mul_top]
      exact _root_.mul_ne_zero (leadingCoeff_ne_zero hg) (pow_ne_zero _ (leadingCoeff_ne_zero hne))
    rw [hd,SkewPolynomial.coeff_sub,hzero r₂ h₂,hzero r₁ h₁,sub_self] at hn
    exact hn rfl
  refine ⟨hq,?_⟩
  rw [hq] at he
  exact add_left_cancel he

theorem left_division (f g : SkewPolynomial k) (hg : g ≠ 0) :
    ∃! qr : SkewPolynomial k × SkewPolynomial k,
      f=g*qr.1+qr.2 ∧ (qr.2=0 ∨ natDegree qr.2 < natDegree g) := by
  obtain ⟨q,r,he,hb⟩ := left_division_exists f g hg
  refine ⟨⟨q,r⟩,⟨he,hb⟩,?_⟩
  rintro ⟨q',r'⟩ ⟨he',hb'⟩
  have h := left_division_unique g hg q' r' q r (he'.symm.trans he) hb' hb
  exact Prod.ext h.1 h.2

/-- Left ideals of the opposite ring are right ideals of same S. -/
theorem opposite_ideal_generator (I : Ideal (SkewPolynomial k)ᵐᵒᵖ) :
    ∃ g : (SkewPolynomial k)ᵐᵒᵖ, ∀ f, f ∈ I ↔ ∃ q, f=q*g := by
  classical
  by_cases hI : I=⊥
  · subst I
    exact ⟨0,by intro f; simp⟩
  have hx : ∃ f : (SkewPolynomial k)ᵐᵒᵖ, f ∈ I ∧ f ≠ 0 := by
    by_contra h
    apply hI
    apply le_antisymm ?_ _root_.bot_le
    intro f hf
    have hz : f=0 := by
      by_contra hf0
      exact h ⟨f,hf,hf0⟩
    simpa only [hz] using (⊥ : Ideal (SkewPolynomial k)ᵐᵒᵖ).zero_mem
  have hex : ∃ n : ℕ, ∃ g : (SkewPolynomial k)ᵐᵒᵖ,
      g ∈ I ∧ g ≠ 0 ∧ natDegree (MulOpposite.unop g)=n := by
    obtain ⟨g,hg,hg0⟩ := hx
    exact ⟨natDegree (MulOpposite.unop g),g,hg,hg0,rfl⟩
  obtain ⟨g,hg,hg0,hdeg⟩ := Nat.find_spec hex
  refine ⟨g,?_⟩
  intro f
  constructor
  · intro hf
    have hgu : MulOpposite.unop g ≠ 0 := by simpa using hg0
    obtain ⟨q,r,he,hb⟩ := left_division_exists (MulOpposite.unop f) (MulOpposite.unop g) hgu
    have he' : f=MulOpposite.op q*g+MulOpposite.op r := by
      simpa only [MulOpposite.op_add,MulOpposite.op_mul,MulOpposite.op_unop] using congrArg MulOpposite.op he
    have hr : MulOpposite.op r ∈ I := by
      have hmul : MulOpposite.op q*g ∈ I := I.smul_mem _ hg
      have hz : MulOpposite.op r=f-MulOpposite.op q*g := by rw [he']; abel
      rw [hz]
      exact I.sub_mem hf hmul
    have hr0 : r=0 := by
      rcases hb with hr0 | hlt
      · exact hr0
      · by_contra hr0
        have hro : MulOpposite.op r ≠ 0 := by simpa using hr0
        have hmin := Nat.find_min' hex ⟨MulOpposite.op r,hr,hro,rfl⟩
        change Nat.find hex ≤ natDegree r at hmin
        omega
    exact ⟨MulOpposite.op q,by simpa only [hr0,MulOpposite.op_zero,add_zero] using he'⟩
  · rintro ⟨q,rfl⟩
    exact I.smul_mem q hg

/-- Existing class on the OPPOSITE ring. No CommRing inserted. -/
def principalRightIdealRing : IsPrincipalIdealRing (SkewPolynomial k)ᵐᵒᵖ where
  principal I := by
    obtain ⟨g,hg⟩ := opposite_ideal_generator I
    refine ⟨g,?_⟩
    ext f
    rw [Ideal.mem_span_singleton']
    constructor
    · intro hf
      obtain ⟨q,hq⟩ := (hg f).mp hf
      exact ⟨q,hq.symm⟩
    · rintro ⟨q,hq⟩
      exact (hg f).mpr ⟨q,hq.symm⟩

end LocalDensityMass.FrobeniusSkewLeftDivision
