import LocalDensityMass.Foundations.OrthogonalGroups.IntrinsicRadical

/-! Binary calculation in lem:beta-intrinsic-radical. The Gram
presentation is explicit. No O'Meara normal-form existence is assumed. -/
noncomputable section
namespace LocalDensityMass
open scoped Classical
namespace DyadicBase
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- An odd gap below v(2) forces a divisible square term one layer deeper. -/
theorem two_dvd_mul_sq_deeper (a t : A) (ν : ℕ)
    (ha : IsDiscreteValuationRing.addVal A a = (ν : ℕ∞))
    (hν : ν < D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1)
    (hd : (2 : A) ∣ a*t^2) :
    D.uniformizer ∣ t ∧ 2*D.uniformizer ∣ a*t^2 := by
  by_cases ht : t=0
  · simp [ht]
  have htval : IsDiscreteValuationRing.addVal A t ≠ ⊤ :=
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ht
  let k := (IsDiscreteValuationRing.addVal A t).toNat
  have hv : IsDiscreteValuationRing.addVal A (a*t^2) = ((ν+2*k : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_pow,ha,
      ← ENat.coe_toNat htval]
    simp [k,nsmul_eq_mul]
  have he : D.ramificationIndex ≤ ν+2*k := by
    have hh := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
    rw [D.ramification_eq_valuation,hv] at hh
    exact_mod_cast hh
  have hk : 1 ≤ k := by omega
  have he' : D.ramificationIndex+1 ≤ ν+2*k := by omega
  constructor
  · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [IsDiscreteValuationRing.addVal_uniformizer D.uniformizer_irreducible,
      ← ENat.coe_toNat htval]
    exact_mod_cast hk
  · apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [IsDiscreteValuationRing.addVal_mul,D.ramification_eq_valuation,
      IsDiscreteValuationRing.addVal_uniformizer D.uniformizer_irreducible,hv]
    exact_mod_cast he'
/-- Exact square-divisibility threshold, retaining a zero coefficient. -/
theorem two_dvd_mul_sq_iff (a t : A) (ν : ℕ)
    (ha : IsDiscreteValuationRing.addVal A a = (ν : ℕ∞))
    (hν : ν < D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1) :
    (2 : A) ∣ a*t^2 ↔ D.uniformizer^((D.ramificationIndex-ν+1)/2) ∣ t := by
  by_cases ht : t=0
  · simp [ht]
  have htval : IsDiscreteValuationRing.addVal A t ≠ ⊤ :=
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ht
  let k := (IsDiscreteValuationRing.addVal A t).toNat
  have hv : IsDiscreteValuationRing.addVal A (a*t^2) = ((ν+2*k : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_pow,ha,
      ← ENat.coe_toNat htval]
    simp [k,nsmul_eq_mul]
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd,← IsDiscreteValuationRing.addVal_le_iff_dvd,
    D.ramification_eq_valuation,D.uniformizer_irreducible.addVal_pow,hv,
    ← ENat.coe_toNat htval]
  have hl : (D.ramificationIndex : ℕ∞) ≤ ((ν+2*k : ℕ) : ℕ∞) ↔
      D.ramificationIndex ≤ ν+2*k := by exact_mod_cast Iff.rfl
  have hr : (((D.ramificationIndex-ν+1)/2 : ℕ) : ℕ∞) ≤ (k : ℕ∞) ↔
      (D.ramificationIndex-ν+1)/2 ≤ k := by exact_mod_cast Iff.rfl
  change _ ↔ _ at hr
  rw [hl,hr]
  omega

/-- The rank-four normal-form correction has zero residue after division by a.
The integral correction equation is explicit; its divisibility is derived. -/
theorem reduction_eq_of_mul_sub_eq_two (a d d' ρ : A) (ν : ℕ)
    (ha : IsDiscreteValuationRing.addVal A a = (ν : ℕ∞))
    (hν : ν < D.ramificationIndex) (hc : a*(d'-d)=2*ρ) :
    D.reduction d'=D.reduction d := by
  have hd : D.uniformizer ∣ d'-d := by
    by_contra hn
    have hv : IsDiscreteValuationRing.addVal A (d'-d)=0 := by
      apply ENat.lt_one_iff_eq_zero.mp
      apply lt_of_not_ge
      intro hh
      apply hn
      apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      rwa [IsDiscreteValuationRing.addVal_uniformizer D.uniformizer_irreducible]
    have hh : (2 : A) ∣ a*(d'-d) := by rw [hc]; exact dvd_mul_right _ _
    have hb := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hh
    rw [D.ramification_eq_valuation,IsDiscreteValuationRing.addVal_mul,ha,hv,add_zero] at hb
    have he : D.ramificationIndex ≤ ν := by exact_mod_cast hb
    omega
  have hr : D.reduction (d'-d)=0 := by
    have hm : d'-d ∈ RingHom.ker D.reduction := by
      rw [D.reduction_kernel]; exact Ideal.mem_span_singleton.mpr hd
    exact hm
  rw [map_sub,sub_eq_zero] at hr
  exact hr

/-- An odd error depth below 2e cannot be improved by an integral square. -/
theorem odd_depth_no_square (η : A) (q : ℕ)
    (hη : IsDiscreteValuationRing.addVal A η=(q : ℕ∞))
    (hq : q<2*D.ramificationIndex) (ho : q%2=1) (t : A) :
    ¬D.uniformizer^(q+1) ∣ 1+η-t^2 := by
  intro hd
  have he := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hd
  rw [D.uniformizer_irreducible.addVal_pow] at he
  have hlt : IsDiscreteValuationRing.addVal A η <
      IsDiscreteValuationRing.addVal A (1+η-t^2) :=
    lt_of_lt_of_le (by rw [hη]; exact_mod_cast Nat.lt_succ_self q) he
  have hs : IsDiscreteValuationRing.addVal A (t^2-1)=(q : ℕ∞) := by
    have hh := (IsDiscreteValuationRing.addVal A).map_sub_eq_of_lt_left hlt
    have heq : η-(1+η-t^2)=t^2-1 := by ring
    rwa [heq,hη] at hh
  have ht : t-1 ≠ 0 := by
    intro hz
    have ht1 : t=1 := sub_eq_zero.mp hz
    simp only [ht1,one_pow,sub_self,IsDiscreteValuationRing.addVal_zero] at hs
    exact ENat.top_ne_coe q hs
  have htval : IsDiscreteValuationRing.addVal A (t-1) ≠ ⊤ :=
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ht
  let k := (IsDiscreteValuationRing.addVal A (t-1)).toNat
  have hkval : IsDiscreteValuationRing.addVal A (t-1)=(k : ℕ∞) := (ENat.coe_toNat htval).symm
  have hf : t^2-1=(t-1)*((t-1)+2) := by ring
  rw [hf,IsDiscreteValuationRing.addVal_mul,hkval] at hs
  by_cases hk : k<D.ramificationIndex
  · have hl : IsDiscreteValuationRing.addVal A (t-1)<IsDiscreteValuationRing.addVal A 2 := by
      rw [hkval,D.ramification_eq_valuation]; exact_mod_cast hk
    rw [(IsDiscreteValuationRing.addVal A).map_add_eq_of_lt_left hl,hkval] at hs
    have hh : k+k=q := by exact_mod_cast hs
    omega
  · have hle : (D.ramificationIndex : ℕ∞) ≤
        IsDiscreteValuationRing.addVal A ((t-1)+2) := by
      have hv1 : (D.ramificationIndex : ℕ∞) ≤ IsDiscreteValuationRing.addVal A (t-1) := by
        rw [hkval]; exact_mod_cast Nat.le_of_not_gt hk
      have hv2 : (D.ramificationIndex : ℕ∞) ≤ IsDiscreteValuationRing.addVal A 2 := by
        rw [D.ramification_eq_valuation]
      exact (le_min hv1 hv2).trans ((IsDiscreteValuationRing.addVal A).map_add _ _)
    have hh : ((2*D.ramificationIndex : ℕ) : ℕ∞) ≤ (q : ℕ∞) := by
      rw [← hs]
      have hl : (D.ramificationIndex : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast Nat.le_of_not_gt hk
      calc
        ((2*D.ramificationIndex : ℕ) : ℕ∞) =
            (D.ramificationIndex : ℕ∞)+D.ramificationIndex := by simp; ring
        _ ≤ (k : ℕ∞)+IsDiscreteValuationRing.addVal A ((t-1)+2) := add_le_add hl hle
    have hh' : 2*D.ramificationIndex ≤ q := by exact_mod_cast hh
    omega

end DyadicBase

namespace QuadraticDefect
open nonZeroDivisors
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

/-- Finite normalized precision for an integral nonzero element gives
an integral square error, without a completeness or root premise. -/
theorem exists_integral_error_of_le_exponent (x : A) (hx : x≠0) (m : ℕ)
    (hm : (m : ℕ∞) ≤ exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F x)) :
    ∃ t : A, D.uniformizer^m ∣ x-t^2 := by
  have hxF : algebraMap A F x ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hx
  have hI : normalizedIdeal (A := A) (algebraMap A F x) ≤ Ideal.span {D.uniformizer^m} := by
    apply (DVR.idealExponent_le_iff D.uniformizer D.uniformizer_irreducible _ _).mp
    simpa [exponent] using hm
  have hxone : FractionalIdeal.spanSingleton A⁰ (algebraMap A F x) ≤ 1 :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr ((FractionalIdeal.mem_one_iff A⁰).mpr ⟨x,rfl⟩)
  have hD : ideal (A := A) (algebraMap A F x) ≤
      (Ideal.span {D.uniformizer^m} : FractionalIdeal A⁰ F) := by
    rw [ideal_recover _ hxF]
    calc
      _ ≤ FractionalIdeal.spanSingleton A⁰ (algebraMap A F x)*
          (Ideal.span {D.uniformizer^m} : FractionalIdeal A⁰ F) :=
        mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hI) _
      _ ≤ 1*(Ideal.span {D.uniformizer^m} : FractionalIdeal A⁰ F) := mul_le_mul_left hxone _
      _ = _ := one_mul _
  obtain ⟨t,ht⟩ := exists_integral_error (F := F) D.uniformizer D.uniformizer_irreducible 1 x
    one_ne_zero (Ideal.span {D.uniformizer^m})
    (DVR.span_pow_ne_bot D.uniformizer D.uniformizer_irreducible m)
    (by simp) (by simp) (by simpa [scaled] using hD)
  exact ⟨t,by simpa only [one_mul,Ideal.mem_span_singleton] using ht⟩

/-- An integral square error bounds the normalized all-field defect
when the element is a unit. -/
theorem le_exponent_of_integral_error_unit (x : A) (hx : IsUnit x) (t : A) (m : ℕ)
    (he : D.uniformizer^m ∣ x-t^2) :
    (m : ℕ∞) ≤ exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F x) := by
  obtain ⟨u,rfl⟩ := hx
  have hxF : algebraMap A F (u : A) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne u.ne_zero
  apply (le_exponent_iff_approximation D.uniformizer D.uniformizer_irreducible _ hxF m).mpr
  refine ⟨algebraMap A F t,FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_⟩
  have hm : (↑u⁻¹ : A)*(↑u-t^2) ∈ Ideal.span {D.uniformizer^m} :=
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr he)
  have hinv : algebraMap A F (↑u⁻¹ : A)=(algebraMap A F (u : A))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,Units.inv_mul,map_one]
  rw [← hinv,← map_pow,← map_sub,← map_mul]
  rw [FractionalIdeal.mem_coeIdeal]
  exact ⟨_,hm,rfl⟩

/-- Odd-depth unit perturbations below 2e have exact finite all-field defect.
No root converse, best-error premise or completeness is used. -/
theorem exponent_one_add_of_odd_depth (η : A) (q : ℕ)
    (hη : IsDiscreteValuationRing.addVal A η=(q : ℕ∞))
    (hq : q<2*D.ramificationIndex) (ho : q%2=1) :
    exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F (1+η))=(q : ℕ∞) := by
  have hηpos : 0<q := by omega
  have hunit : IsUnit (1+η) := by
    apply IsDiscreteValuationRing.addVal_eq_zero_iff.mp
    have hlt : IsDiscreteValuationRing.addVal A (1 : A)<IsDiscreteValuationRing.addVal A η := by
      rw [IsDiscreteValuationRing.addVal_one,hη]; exact_mod_cast hηpos
    rw [(IsDiscreteValuationRing.addVal A).map_add_eq_of_lt_left hlt,
      IsDiscreteValuationRing.addVal_one]
  apply le_antisymm
  · by_contra hn
    have hm : ((q+1 : ℕ) : ℕ∞) ≤
        exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F (1+η)) := by
      by_cases ht : exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F (1+η))=⊤
      · rw [ht]; exact le_top
      · have hc := ENat.coe_toNat ht
        rw [← hc] at hn ⊢
        have hh : q<(exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F (1+η))).toNat := by
          exact_mod_cast lt_of_not_ge hn
        exact_mod_cast (by omega : q+1≤(exponent (A := A) D.uniformizer D.uniformizer_irreducible (algebraMap A F (1+η))).toNat)
    obtain ⟨t,ht⟩ := exists_integral_error_of_le_exponent (F := F) D (1+η) hunit.ne_zero (q+1) hm
    exact D.odd_depth_no_square η q hη hq ho t ht
  · apply le_exponent_of_integral_error_unit (F := F) D (1+η) hunit 1 q
    simp only [one_pow,add_sub_cancel_left]
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [D.uniformizer_irreducible.addVal_pow,hη]

end QuadraticDefect

namespace BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (L : BasedLattice A F 2) (D : DyadicBase A κ) (a d : A)
variable (hg : L.gram = !![a,1;1,2*d])

include hg

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The binary pairing, with c=2d. -/
theorem binary_pairing (x y : Fin 2 → A) :
    L.h x y = a*x 0*y 0+x 0*y 1+x 1*y 0+2*d*x 1*y 1 := by
  simp [h,hg,Matrix.toBilin'_apply,Fin.sum_univ_two]
  ring

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem binary_norm (x : Fin 2 → A) :
    L.Q x = a*(x 0)^2+2*x 0*x 1+2*d*(x 1)^2 := by
  change L.h x x = _
  rw [L.binary_pairing a d hg]
  ring

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Signed binary determinant, with the paper's h-Gram convention. -/
theorem binary_signedDeterminant : -L.gram.det = 1-2*a*d := by
  rw [hg,Matrix.det_fin_two]
  change -(a*(2*d)-1*1)=1-2*a*d
  ring

include D in
/-- The binary Gram has unit determinant, derived from its residue. -/
theorem binary_det_isUnit : IsUnit L.gram.det := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
  change D.reduction L.gram.det ≠ 0
  have he : L.gram.det=2*a*d-1 := by
    have hh := L.binary_signedDeterminant a d hg
    linear_combination -hh
  rw [he,map_sub,map_mul,map_mul,map_ofNat,map_one]
  have h2 : (2 : κ)=0 := CharP.cast_eq_zero κ 2
  simp [h2]

/-- These binary planes are unimodular. No inverse is supplied. -/
theorem binary_unimodular : L.IsModular D.uniformizer 0 :=
  (ScaledUnimodularGram.ofDetFactorization L.gram (L.binary_det_isUnit D a d hg)
    (by simp : L.gram=D.uniformizer^0 • L.gram)).isModular D.uniformizer_irreducible.ne_zero

variable (ν : ℕ) (ha : IsDiscreteValuationRing.addVal A a = (ν : ℕ∞))
    (hν : ν < D.ramificationIndex) (ho : (D.ramificationIndex-ν)%2=1)

include hg

/-- The B_0 condition is the divisibility of the first square term. -/
theorem binaryNormLattice_mem_iff (x : Fin 2 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔ (2 : A) ∣ a*(x 0)^2 := by
  change (∀ y, D.uniformizer^0 ∣ L.h x y) ∧ 2*D.uniformizer^0 ∣ L.Q x ↔ _
  simp only [pow_zero,mul_one,one_dvd,forall_const,true_and]
  rw [L.binary_norm a d hg]
  have ht : (2 : A) ∣ 2*x 0*x 1+2*d*(x 1)^2 := by
    exact ⟨x 0*x 1+d*(x 1)^2,by ring⟩
  rw [add_assoc]
  constructor
  · intro hx
    simpa using dvd_sub hx ht
  · intro hx; exact dvd_add hx ht

include ha hν ho

/-- For every B_0 representative, Q/2 reduces to d times its second square. -/
theorem binary_reducedQuadratic (x : L.normLattice D.uniformizer 0) :
    L.reducedIntegralQuadratic D 0 x = D.reduction d*(D.reduction (x.val 1))^2 := by
  have hd := (L.binaryNormLattice_mem_iff D a d hg x.val).mp x.property
  obtain ⟨ht,⟨b,hb⟩⟩ := D.two_dvd_mul_sq_deeper a (x.val 0) ν ha hν ho hd
  have hq : L.integralQValue D.uniformizer 0 x =
      D.uniformizer*b+x.val 0*x.val 1+d*(x.val 1)^2 := by
    apply mul_left_cancel₀ (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0) : (2 : A) ≠ 0)
    rw [show 2*L.integralQValue D.uniformizer 0 x = L.Q x from
      by simpa using L.integralQValue_spec D.uniformizer 0 x]
    rw [L.binary_norm a d hg,hb]
    ring
  have htred : D.reduction (x.val 0) = 0 := by
    have hm : x.val 0 ∈ RingHom.ker D.reduction := by
      rw [D.reduction_kernel]; exact Ideal.mem_span_singleton.mpr ht
    exact hm
  rw [reducedIntegralQuadratic_apply,hq]
  simp [map_add,map_mul,map_pow,D.reduction_uniformizer,htred]

/-- The binary B_0 polar is identically zero. This is derived on representatives. -/
theorem binary_residual_polar_zero (x y : L.Residual D 0) :
    letI := L.residualModule D 0
    QuadraticMap.polar (L.residualQuadratic D 0) x y = 0 := by
  letI := L.residualModule D 0
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (L.quadraticKernel D 0) x
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (L.quadraticKernel D 0) y
  apply (L.residualQuadratic_polar_mk_eq_zero_iff D 0 x y).mpr
  have hx := (D.two_dvd_mul_sq_deeper a (x.val 0) ν ha hν ho
    ((L.binaryNormLattice_mem_iff D a d hg x.val).mp x.property)).1
  have hy := (D.two_dvd_mul_sq_deeper a (y.val 0) ν ha hν ho
    ((L.binaryNormLattice_mem_iff D a d hg y.val).mp y.property)).1
  have h2 : D.uniformizer ∣ (2 : A) := by
    rw [D.two_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.ne_of_gt D.ramification_pos)) _
  simp only [Nat.zero_add,pow_one]
  rw [L.binary_pairing a d hg]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx a) (y.val 0))
    (dvd_mul_of_dvd_left hx _)) (dvd_mul_of_dvd_right hy _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 d) (x.val 1)) (y.val 1))

/-- The binary residual quotient has dimension at most one. -/
theorem binary_residualDimension_le_one : L.residualDimension D 0 ≤ 1 := by
  letI := L.residualModule D 0
  letI := L.residual_finiteDimensional D 0
  have hker : Quadratic.polarRadical (L.residualQuadratic D 0) = ⊤ := by
    apply top_unique
    intro x _
    exact LinearMap.mem_ker.mpr (LinearMap.ext
      (fun y => L.binary_residual_polar_zero D a d hg ν ha hν ho x y))
  have hb := Quadratic.polarRadical_finrank_le_one (L.residualQuadratic D 0)
    (L.residual_quadratic_radical_eq_bot D 0)
  rw [hker,finrank_top] at hb
  exact hb

/-- The binary residual contributes dimension one precisely when c/2 is a unit. -/
theorem binary_residualDimension_eq_one_iff :
    L.residualDimension D 0 = 1 ↔ IsUnit d := by
  have hb := L.binary_residualDimension_le_one D a d hg ν ha hν ho
  have hu : D.reduction d ≠ 0 ↔ IsUnit d := by
    rw [← IsLocalRing.notMem_maximalIdeal,
      D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]
    rfl
  letI := L.residualModule D 0
  constructor
  · intro hd
    apply hu.mp
    intro hz
    have hzero : L.residualDimension D 0 = 0 := by
      apply (L.residualDimension_zero_iff D 0).mpr
      apply L.residual_subsingleton_of_reduced_zero D 0
      intro x
      rw [L.binary_reducedQuadratic D a d hg ν ha hν ho x,hz,zero_mul]
    omega
  · intro hd
    have hnonzero : L.residualDimension D 0 ≠ 0 := by
      intro hz
      have he : (![0,1] : Fin 2 → A) ∈ L.normLattice D.uniformizer 0 :=
        (L.binaryNormLattice_mem_iff D a d hg _).mpr (by simp)
      letI := (L.residualDimension_zero_iff D 0).mp hz
      have hezero : L.reducedIntegralQuadratic D 0 ⟨![0,1],he⟩ = 0 := by
        change L.residualQuadratic D 0 (Submodule.Quotient.mk ⟨![0,1],he⟩) = 0
        have hzq : (Submodule.Quotient.mk (⟨![0,1],he⟩ : L.normLattice D.uniformizer 0) : L.Residual D 0) = 0 :=
          Subsingleton.elim _ _
        rw [hzq]
        exact (L.residualQuadratic D 0).map_zero
      rw [L.binary_reducedQuadratic D a d hg ν ha hν ho] at hezero
      simp only [Matrix.cons_val_one,Matrix.cons_val_zero,map_one,one_pow,mul_one] at hezero
      exact (hu.mpr hd) hezero
    omega

/-- Zero and nonzero binary residuals are both included in the exact dimension formula. -/
theorem binary_residualDimension :
    L.residualDimension D 0 = if IsUnit d then 1 else 0 := by
  classical
  split_ifs with hd
  · exact (L.binary_residualDimension_eq_one_iff D a d hg ν ha hν ho).mpr hd
  · have hne := mt (L.binary_residualDimension_eq_one_iff D a d hg ν ha hν ho).mp hd
    have hb := L.binary_residualDimension_le_one D a d hg ν ha hν ho
    omega

/-- The B_0 formula in the standard binary coordinates. -/
theorem binaryNormLattice_mem_iff_pow_dvd (x : Fin 2 → A) :
    x ∈ L.normLattice D.uniformizer 0 ↔
      D.uniformizer^((D.ramificationIndex-ν+1)/2) ∣ x 0 := by
  rw [L.binaryNormLattice_mem_iff D a d hg,
    D.two_dvd_mul_sq_iff a (x 0) ν ha hν ho]

/-- Unit c/2 is exactly valuation e+nu of the error at the square 1.
This does not assert best-error attainment or identify the all-field defect. -/
theorem binary_residualDimension_eq_one_iff_detError :
    L.residualDimension D 0=1 ↔
      IsDiscreteValuationRing.addVal A (1+L.gram.det) =
        ((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [L.binary_residualDimension_eq_one_iff D a d hg ν ha hν ho]
  have he : 1+L.gram.det = 2*a*d := by
    have hh := L.binary_signedDeterminant a d hg
    linear_combination -hh
  rw [he,IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_mul,
    D.ramification_eq_valuation,ha,← IsDiscreteValuationRing.addVal_eq_zero_iff]
  constructor
  · intro hd; simp [hd]
  · intro hd
    by_cases ht : IsDiscreteValuationRing.addVal A d = ⊤
    · exfalso
      simp only [ht,add_top] at hd
      exact ENat.top_ne_coe (D.ramificationIndex+ν) (by simpa only [Nat.cast_add] using hd)
    · have hn := ENat.coe_toNat ht
      rw [← hn] at hd
      have hh : D.ramificationIndex+ν+(IsDiscreteValuationRing.addVal A d).toNat =
          D.ramificationIndex+ν := by exact_mod_cast hd
      have hz : (IsDiscreteValuationRing.addVal A d).toNat=0 := by omega
      rw [← hn,hz]; rfl

/-- Both displayed rank-four first planes have the same residual dimension. -/
theorem binary_residualDimension_eq_of_fourCorrection
    (L' : BasedLattice A F 2) (d' ρ : A) (hg' : L'.gram = !![a,1;1,2*d'])
    (hc : a*(d'-d)=2*ρ) : L.residualDimension D 0=L'.residualDimension D 0 := by
  have he := D.reduction_eq_of_mul_sub_eq_two a d d' ρ ν ha hν hc
  have hu : IsUnit d ↔ IsUnit d' := by
    have hl : D.reduction d ≠ 0 ↔ IsUnit d := by
      rw [← IsLocalRing.notMem_maximalIdeal,
        D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]; rfl
    have hr : D.reduction d' ≠ 0 ↔ IsUnit d' := by
      rw [← IsLocalRing.notMem_maximalIdeal,
        D.uniformizer_irreducible.maximalIdeal_eq,← D.reduction_kernel]; rfl
    rw [← hl,← hr,he]
  rw [L.binary_residualDimension D a d hg ν ha hν ho,
    L'.binary_residualDimension D a d' hg' ν ha hν ho]
  simp only [hu]

/-- The binary determinant-defect criterion; square defects remain at infinity. -/
theorem binary_residualDimension_eq_one_iff_defect :
    L.residualDimension D 0=1 ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (-L.gram.det))=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [L.binary_residualDimension_eq_one_iff D a d hg ν ha hν ho]
  have he : -L.gram.det=1+(-(2*a*d)) := by
    rw [L.binary_signedDeterminant a d hg]; ring
  have hunit : IsUnit (-L.gram.det) := (L.binary_det_isUnit D a d hg).neg
  constructor
  · intro hd
    rw [he]
    apply QuadraticDefect.exponent_one_add_of_odd_depth (F := F) D (-(2*a*d)) (D.ramificationIndex+ν)
    · rw [(IsDiscreteValuationRing.addVal A).map_neg,IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_mul,D.ramification_eq_valuation,ha,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hd]
      simp
    · omega
    · omega
  · intro hδ
    by_contra hn
    have hv : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal A d := by
      apply le_of_not_gt
      intro hh
      exact hn (IsDiscreteValuationRing.addVal_eq_zero_iff.mp (ENat.lt_one_iff_eq_zero.mp hh))
    have hdiv : D.uniformizer^(D.ramificationIndex+ν+1) ∣ -L.gram.det-1^2 := by
      apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      have he' : -L.gram.det-1^2=-(2*a*d) := by rw [he]; ring
      rw [he',D.uniformizer_irreducible.addVal_pow,(IsDiscreteValuationRing.addVal A).map_neg,
        IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_mul,
        D.ramification_eq_valuation,ha]
      simpa only [Nat.cast_add,Nat.cast_one,add_comm] using add_le_add_left hv
        ((D.ramificationIndex : ℕ∞)+(ν : ℕ∞))
    have hh := QuadraticDefect.le_exponent_of_integral_error_unit (F := F) D
      (-L.gram.det) hunit 1 (D.ramificationIndex+ν+1) hdiv
    rw [hδ] at hh
    have hh' : D.ramificationIndex+ν+1≤D.ramificationIndex+ν := by exact_mod_cast hh
    omega

/-- The exact binary even-rank part of the parity criterion. -/
theorem binary_residualDimension_odd_iff_defect :
    Odd (L.residualDimension D 0) ↔
      QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
        (algebraMap A F (-L.gram.det))=((D.ramificationIndex+ν : ℕ) : ℕ∞) := by
  rw [← L.binary_residualDimension_eq_one_iff_defect D a d hg ν ha hν ho]
  have hb := L.binary_residualDimension_le_one D a d hg ν ha hν ho
  constructor
  · rintro ⟨k,hk⟩; omega
  · intro he; rw [he]; exact ⟨0,by decide⟩

end BasedLattice
end LocalDensityMass
