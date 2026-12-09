import LocalDensityMass.Invariants.PolynomialLeadingExponents
import LocalDensityMass.Foundations.CommutativeAlgebra.GenericPolynomialRelations

/-! Leading-relation cancellation and finite whole-generic-ideal witnesses
for the same polynomial presentation. One scalar clears all selected coefficients
and their leading-coefficient inverses. Whole-algebra generic freeness remains open. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace LocalDensityMass.GenericLeadingRelations
open PolynomialLeadingExponents
variable {σ k : Type*} [LinearOrder σ] [Field k]

/-- Cancellation by the divisor relation and both leading coefficients. -/
def cancel (p q : MvPolynomial σ k) : MvPolynomial σ k :=
  p - MvPolynomial.monomial (ofLex (leading p) - ofLex (leading q))
    (p.coeff (ofLex (leading p)) / q.coeff (ofLex (leading q))) * q

/-- The selected leading coefficient is genuinely cancelled. -/
theorem cancel_coefficient {p q : MvPolynomial σ k} (hq : q ≠ 0)
    (hdiv : ofLex (leading q) ≤ ofLex (leading p)) :
    (cancel p q).coeff (ofLex (leading p)) = 0 := by
  have hd := tsub_add_cancel_of_le hdiv
  have hc := MvPolynomial.coeff_monomial_mul (ofLex (leading q))
    (ofLex (leading p) - ofLex (leading q))
    (p.coeff (ofLex (leading p)) / q.coeff (ofLex (leading q))) q
  rw [hd,div_mul_cancel₀ _ (leading_coeff_ne_zero hq)] at hc
  rw [cancel,MvPolynomial.coeff_sub,hc,sub_self]

/-- The correction is in the entire ideal whenever its divisor relation is. -/
theorem cancel_difference (I : Ideal (MvPolynomial σ k)) (p q : MvPolynomial σ k)
    (hq : q ∈ I) : p - cancel p q ∈ I := by
  rw [cancel,sub_sub_cancel]
  exact I.mul_mem_left _ hq

/-- Every nonzero cancelled remainder strictly decreases in the well-founded additive order. -/
theorem cancel_strict {p q : MvPolynomial σ k} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdiv : ofLex (leading q) ≤ ofLex (leading p)) (hr : cancel p q ≠ 0) :
    leading (cancel p q) < leading p := by
  classical
  let t := MvPolynomial.monomial (ofLex (leading p) - ofLex (leading q))
    (p.coeff (ofLex (leading p)) / q.coeff (ofLex (leading q))) * q
  have ht : leading t = leading p := by
    rw [monomial_shift_coeff hq _ (div_ne_zero (leading_coeff_ne_zero hp) (leading_coeff_ne_zero hq))]
    change toLex (ofLex (leading p) - ofLex (leading q) + ofLex (leading q)) = leading p
    rw [tsub_add_cancel_of_le hdiv]
    rfl
  apply strict_of_cancel hr _ (cancel_coefficient hq hdiv)
  intro d hd
  have hc := MvPolynomial.mem_support_iff.mp hd
  by_cases hpd : p.coeff d = 0
  · have htd : t.coeff d ≠ 0 := by
      intro hz
      apply hc
      change (p-t).coeff d = 0
      rw [MvPolynomial.coeff_sub,hpd,hz,sub_self]
    exact (support_le t (MvPolynomial.mem_support_iff.mpr htd)).trans ht.le
  · exact support_le p (MvPolynomial.mem_support_iff.mpr hpd)

/-- Genuine well-founded decrease on polynomial remainders; zero is a terminal case. -/
theorem remainder_wellFounded [Finite σ] :
    WellFounded (fun p q : MvPolynomial σ k => leading p < leading q) :=
  (wellFounded_lt (α := Lex (σ →₀ ℕ))).onFun

/-- Finite leading witnesses generate the entire ideal by well-founded cancellation. -/
theorem generates_of_cover [Finite σ] (I : Ideal (MvPolynomial σ k))
    {ι : Type*} (p : ι → MvPolynomial σ k)
    (hp : ∀ e, p e ∈ I ∧ p e ≠ 0)
    (hcover : ∀ q ∈ I, q ≠ 0 → ∃ e, ofLex (leading (p e)) ≤ ofLex (leading q)) :
    Ideal.span (Set.range p) = I := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact (hp e).1
  · intro q hq
    have hall : ∀ r : MvPolynomial σ k, r ∈ I → r ∈ Ideal.span (Set.range p) := by
      intro r
      induction r using (remainder_wellFounded (σ := σ) (k := k)).induction with
      | h r ih =>
        intro hr
        by_cases hz : r = 0
        · exact hz ▸ Ideal.zero_mem _
        obtain ⟨e,he⟩ := hcover r hr hz
        have hrI : cancel r (p e) ∈ I :=
          I.sub_mem hr (I.mul_mem_left _ (hp e).1)
        have hrem : cancel r (p e) ∈ Ideal.span (Set.range p) := by
          by_cases hzero : cancel r (p e) = 0
          · exact hzero ▸ Ideal.zero_mem _
          · exact ih _ (cancel_strict hz (hp e).2 he hzero) hrI
        have hcor : r - cancel r (p e) ∈ Ideal.span (Set.range p) :=
          cancel_difference _ r (p e) (Ideal.subset_span ⟨e,rfl⟩)
        simpa only [sub_add_cancel] using (Ideal.span (Set.range p)).add_mem hcor hrem
    exact hall q hq

/-- A relation supported entirely outside the leading set is zero. -/
theorem standard_relation_zero (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k)
    (hp : p ∈ I) (hstandard : ∀ d ∈ p.support, d ∉ PolynomialLeadingExponents.degrees I) : p = 0 := by
  by_contra hn
  exact hstandard _ (leading_mem hn) ⟨p,hp,hn,rfl⟩

/-- Standard support for the entire ideal's leading set. -/
def Standard (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) : Prop :=
  ∀ d ∈ p.support, d ∉ PolynomialLeadingExponents.degrees I

/-- Every polynomial has a standard representative modulo the entire ideal. -/
theorem normal_form [Finite σ] (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    ∃ r, p-r ∈ I ∧ Standard I r := by
  classical
  induction p using (remainder_wellFounded (σ := σ) (k := k)).induction with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0,by simp,by simp [Standard]⟩
    by_cases hd : ofLex (leading p) ∈ PolynomialLeadingExponents.degrees I
    · obtain ⟨q,hq,hnq,hdegree⟩ := hd
      have hdiv : ofLex (leading q) ≤ ofLex (leading p) := hdegree.le
      have hcor := cancel_difference I p q hq
      by_cases hz : cancel p q = 0
      · exact ⟨0,by simpa [hz] using hcor,by simp [Standard]⟩
      obtain ⟨r,hr,hstd⟩ := ih _ (cancel_strict hp hnq hdiv hz)
      refine ⟨r,?_,hstd⟩
      simpa only [sub_add_sub_cancel] using I.add_mem hcor hr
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
      have htstd : Standard I t := by
        intro d he
        have hde := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        exact hde ▸ hd
      have hex : ∃ r, (p-t)-r ∈ I ∧ Standard I r := by
        by_cases hz : p-t = 0
        · exact ⟨0,by simp [hz],by simp [Standard]⟩
        · exact ih _ (strict_of_cancel hz hbound hcancel)
      obtain ⟨r,hr,hstd⟩ := hex
      refine ⟨t+r,?_,?_⟩
      · convert hr using 1
        ring
      · intro d he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hdt | hdr
        · exact htstd d hdt
        · exact hstd d hdr

/-- A standard representative is unique; nonzero relations cannot have standard support. -/
theorem normal_form_unique (I : Ideal (MvPolynomial σ k)) {p r s : MvPolynomial σ k}
    (hr : p-r ∈ I) (hs : p-s ∈ I) (hstdR : Standard I r) (hstdS : Standard I s) : r = s := by
  classical
  have hdiff : r-s ∈ I := by
    convert I.sub_mem hs hr using 1
    ring
  apply sub_eq_zero.mp
  apply standard_relation_zero I _ hdiff
  intro d hd
  by_cases hrd : r.coeff d = 0
  · have hsd : s.coeff d ≠ 0 := by
      intro hz
      exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_sub,hrd,hz,sub_self])
    exact hstdS d (MvPolynomial.mem_support_iff.mpr hsd)
  · exact hstdR d (MvPolynomial.mem_support_iff.mpr hrd)

/-- Exact full field-quotient normal-form existence and uniqueness, without an assumed basis. -/
theorem normal_form_exists_unique [Finite σ] (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    ∃! r, p-r ∈ I ∧ Standard I r := by
  obtain ⟨r,hr⟩ := normal_form I p
  exact ⟨r,hr,fun s hs => normal_form_unique I hs.1 hr.1 hs.2 hr.2⟩

variable (B : Type*) [CommRing B] [IsDomain B] (R : Type*) [CommRing R] [Algebra B R]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]
  {τ : Type*} [LinearOrder τ] [Finite τ] (v : τ → R)

omit [IsDomain B] [IsFractionRing B F] in
/-- True finite leading witnesses for the entire same generic polynomial evaluation kernel. -/
theorem relation_family :
    ∃ s : Finset (τ →₀ ℕ), ∃ p : s → MvPolynomial τ F,
      (∀ e : s, GenericPolynomialRelations.genericEval B R F v (p e) = 0 ∧
        p e ≠ 0 ∧ ofLex (leading (p e)) = e.val) ∧
      ∀ q, GenericPolynomialRelations.genericEval B R F v q = 0 → q ≠ 0 →
        ∃ e : s, e.val ≤ ofLex (leading q) :=
  PolynomialLeadingExponents.witnesses (GenericPolynomialRelations.genericKernel B R F v)

/-- ONE nonzero scalar clears all selected relation coefficients and all leading inverses. -/
theorem cleared_relation_family :
    ∃ s : Finset (τ →₀ ℕ), ∃ p : s → MvPolynomial τ F, ∃ a : B, a ≠ 0 ∧
      (∀ e : s, GenericPolynomialRelations.genericEval B R F v (p e) = 0 ∧
        p e ≠ 0 ∧ ofLex (leading (p e)) = e.val) ∧
      (∀ e : s, ∀ d, ∃ r : B, algebraMap B F r = a • (p e).coeff d) ∧
      (∀ e : s, ∃ r : B, algebraMap B F r = a • ((p e).coeff e.val)⁻¹) ∧
      ∀ q, GenericPolynomialRelations.genericEval B R F v q = 0 → q ≠ 0 →
        ∃ e : s, e.val ≤ ofLex (leading q) := by
  classical
  obtain ⟨s,p,hp,hcover⟩ := relation_family B R F v
  let c : Finset F := s.attach.biUnion (fun e => (p e).support.image (fun d => (p e).coeff d)) ∪
    s.attach.image (fun e => ((p e).coeff e.val)⁻¹)
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finset B⁰ c
  refine ⟨s,p,a.val,nonZeroDivisors.ne_zero a.property,hp,?_,?_,hcover⟩
  · intro e d
    by_cases hd : d ∈ (p e).support
    · apply ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨e,Finset.mem_attach _ e,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩)
    · have hz : (p e).coeff d = 0 := by
        simpa only [MvPolynomial.mem_support_iff,not_ne_iff] using hd
      exact ⟨0,by simp [hz]⟩
  · intro e
    apply ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_attach _ e,rfl⟩)

omit [IsDomain B] [IsFractionRing B F] [Finite τ] in
/-- Exact generic evaluation is preserved by cancelling any selected true relation. -/
theorem cancel_eval (p q : MvPolynomial τ F)
    (hq : GenericPolynomialRelations.genericEval B R F v q = 0) :
    GenericPolynomialRelations.genericEval B R F v (cancel p q) =
      GenericPolynomialRelations.genericEval B R F v p := by
  simp only [cancel,map_sub,map_mul,hq,mul_zero,sub_zero]

/-- Transparent presentation/order/leading witnesses/denominator and strict cancellations. -/
def HasLeadingRelations : Prop :=
  ∃ g : Finset R, ∃ o : LinearOrder g,
    letI := o
    Function.Surjective (MvPolynomial.aeval (fun e : g => e.val) : MvPolynomial g B →ₐ[B] R) ∧
    (∀ q : MvPolynomial g B,
      GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) (MvPolynomial.map (algebraMap B F) q) =
        FlatClosure.genericMap B F R (MvPolynomial.aeval (fun e : g => e.val) q)) ∧
    ∃ s : Finset (g →₀ ℕ), ∃ p : s → MvPolynomial g F, ∃ a : B, a ≠ 0 ∧
      (∀ e : s, GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) (p e) = 0 ∧
        p e ≠ 0 ∧ ofLex (leading (p e)) = e.val) ∧
      (∀ e : s, ∀ d, ∃ r : B, algebraMap B F r = a • (p e).coeff d) ∧
      (∀ e : s, ∃ r : B, algebraMap B F r = a • ((p e).coeff e.val)⁻¹) ∧
      Ideal.span (Set.range p) = GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val) ∧
      (∀ q : MvPolynomial g F, ∃! r, q-r ∈ GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val) ∧
        Standard (GenericPolynomialRelations.genericKernel B R F (fun e : g => e.val)) r) ∧
      ∀ q, GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) q = 0 → q ≠ 0 →
        ∃ e : s, e.val ≤ ofLex (leading q) ∧
          GenericPolynomialRelations.genericEval B R F (fun e : g => e.val) (cancel q (p e)) = 0 ∧
          (cancel q (p e) = 0 ∨ leading (cancel q (p e)) < leading q)

omit [LinearOrder τ] [Finite τ] in
/-- Finite type constructs all coordinates and an order. No relation/basis certificate. -/
theorem own_presentation [Algebra.FiniteType B R] : HasLeadingRelations B R F := by
  classical
  obtain ⟨g,hg⟩ := GenericPolynomialRelations.presentation B R
  letI : LinearOrder g := LinearOrder.lift' (Fintype.equivFin g) (Fintype.equivFin g).injective
  obtain ⟨s,p,a,ha,hp,hcoeff,hinv,hcover⟩ := cleared_relation_family B R F (fun e : g => e.val)
  refine ⟨g,inferInstance,hg,GenericPolynomialRelations.base_square B R F (fun e : g => e.val),
    s,p,a,ha,hp,hcoeff,hinv,?_,normal_form_exists_unique _,?_⟩
  · apply generates_of_cover _ p (fun e => ⟨(hp e).1,(hp e).2.1⟩)
    intro q hq hnq
    obtain ⟨e,he⟩ := hcover q hq hnq
    exact ⟨e,by simpa [(hp e).2.2] using he⟩
  intro q hq hnq
  obtain ⟨e,he⟩ := hcover q hq hnq
  refine ⟨e,he,(cancel_eval B R F _ q (p e) (hp e).1).trans hq,?_⟩
  by_cases hz : cancel q (p e) = 0
  · exact Or.inl hz
  · exact Or.inr (cancel_strict hnq (hp e).2.1 (by simpa [(hp e).2.2] using he) hz)
end LocalDensityMass.GenericLeadingRelations
