import LocalDensityMass.Invariants.QuadraticDefect
import LocalDensityMass.Foundations.GroupSchemes.SquareApproximation

/-! Source weight-basis foundations: scaled defects give one inclusion.
Minimality of weight reduces the reverse inclusion to square approximation
modulo the basis-defect ideal. DefectApproximation proves those
approximations through the same interfaces; they are not assumed here. -/

noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.QuadraticDefect
variable {A F : Type*} [CommRing A] [Field F] [Algebra A F] [IsFractionRing A F]

/-- The source summand a d(q/a). -/
def scaled (a q : F) : FractionalIdeal A⁰ F :=
  FractionalIdeal.spanSingleton A⁰ a * ideal (q/a)

@[simp] theorem scaled_zero_right (a : F) : scaled (A := A) a 0 = 0 := by
  have h : ideal (A := A) (0 : F) = 0 := by simpa using ideal_square (A := A) (0 : F)
  simp [scaled, h]

@[simp] theorem scaled_zero_left (q : F) : scaled (A := A) 0 q = 0 := by
  simp [scaled]

/-- Any approximation bounds the intersection summand by its error ideal. -/
theorem scaled_le_error (a q t : F) (ha : a ≠ 0) :
    scaled (A := A) a q ≤ FractionalIdeal.spanSingleton A⁰ (q-a*t^2) := by
  calc
    scaled a q ≤ FractionalIdeal.spanSingleton A⁰ a *
      FractionalIdeal.spanSingleton A⁰ (q/a-t^2) :=
        mul_le_mul_right (ideal_le_error (q/a) t) _
    _ = _ := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 1
      field_simp

/-- A scaled defect always lies in the norm-value principal ideal. -/
theorem scaled_le_principal (a q : F) :
    scaled (A := A) a q ≤ FractionalIdeal.spanSingleton A⁰ q := by
  by_cases ha : a = 0
  · simp [ha]
  · simpa using scaled_le_error (A := A) a q 0 ha

end LocalDensityMass.QuadraticDefect

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))
variable (D : LocalDensityMass.DyadicBase A κ)

/-- Every norm-group value contributes a scaled defect contained in weight. -/
theorem scaledDefect_le_weight {a q : A} (ha : L.IsNormGenerator S a)
    (hq : q ∈ L.normGroup S) :
    QuadraticDefect.scaled (algebraMap A F a) (algebraMap A F q) ≤
      L.fractionalWeight S D.uniformizer := by
  by_cases ha0 : a = 0
  · simp [ha0]
  obtain ⟨t,w,hw,hqeq⟩ := (L.normGroupDecomposition_of_generator S D ha q).mp hq
  have haF : algebraMap A F a ≠ 0 := by simpa using (IsFractionRing.injective A F).ne ha0
  calc
    _ ≤ FractionalIdeal.spanSingleton A⁰
        (algebraMap A F q-algebraMap A F a*(algebraMap A F t)^2) :=
      QuadraticDefect.scaled_le_error _ _ _ haF
    _ = FractionalIdeal.spanSingleton A⁰ (algebraMap A F w) := by
      congr 1
      rw [hqeq]
      simp only [map_add,map_mul,map_pow,add_sub_cancel_left]
    _ ≤ _ := FractionalIdeal.spanSingleton_le_iff_mem.mpr
      ((FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w,hw,rfl⟩)

/-- Finite basis-defect sum plus 2 scale. Zero norm terms vanish. -/
def weightBasisIdeal {ι : Type*} [Fintype ι] (b : Module.Basis ι A S) (a : A) :
    FractionalIdeal A⁰ F :=
  (∑ j, QuadraticDefect.scaled (algebraMap A F a) (algebraMap A F (L.Q (b j)))) +
    FractionalIdeal.spanSingleton A⁰ (2 : F) * L.fractionalScale S

/-- The forward inclusion in source eq:weight-basis-formula. -/
theorem weightBasisIdeal_le_weight {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    {a : A} (ha : L.IsNormGenerator S a) :
    L.weightBasisIdeal S b a ≤ L.fractionalWeight S D.uniformizer := by
  apply sup_le
  · apply Finset.sum_induction (fun j : ι => QuadraticDefect.scaled
      (algebraMap A F a) (algebraMap A F (L.Q (b j))))
      (fun I : FractionalIdeal A⁰ F => I ≤ L.fractionalWeight S D.uniformizer)
    · intro x y hx hy
      exact sup_le hx hy
    · exact bot_le
    · intro j hj
      exact L.scaledDefect_le_weight S D ha ⟨b j,0,by simp,by simp⟩
  · exact L.two_fractionalScale_le_weight S D.uniformizer

/-- Square approximation modulo any ideal containing the polar cross terms. -/
def squareIdealGroup (J : Ideal A) (a : A) (ha : a ∈ L.scaleIdeal S)
    (htwo : Ideal.span {(2 : A)}*L.scaleIdeal S ≤ J) : AddSubgroup A where
  carrier := {z | ∃ t : A, z-a*t^2 ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro z z' ⟨t,ht⟩ ⟨u,hu⟩
    refine ⟨t+u, ?_⟩
    have hc : 2*(a*t*u) ∈ J := htwo (Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (2 : A))
      (by simpa [mul_assoc] using (L.scaleIdeal S).mul_mem_right (t*u) ha))
    convert J.sub_mem (J.add_mem ht hu) hc using 1; ring
  neg_mem' := by
    rintro z ⟨t,ht⟩
    refine ⟨t, ?_⟩
    have hc : 2*(a*t^2) ∈ J := htwo (Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (2 : A)) ((L.scaleIdeal S).mul_mem_right (t^2) ha))
    convert J.sub_mem (J.neg_mem ht) hc using 1; ring

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Finite basis approximations propagate to the entire norm group. -/
theorem squareApproximation_of_basis {ι : Type*} (b : Module.Basis ι A S)
    (J : Ideal A) (a : A) (ha : a ∈ L.scaleIdeal S)
    (htwo : Ideal.span {(2 : A)}*L.scaleIdeal S ≤ J)
    (hb : ∀ j, ∃ t : A, L.Q (b j)-a*t^2 ∈ J) :
    ∀ z ∈ L.normGroup S, ∃ t : A, z-a*t^2 ∈ J := by
  let T := L.squareIdealGroup S J a ha htwo
  have hnorm : ∀ x : S, L.Q x ∈ T := by
    intro x
    have hx : x ∈ Submodule.span A (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact hb j
    | zero => simp
    | add x y hx hy ix iy =>
      have hp := L.Q_polar x y
      dsimp [QuadraticMap.polar] at hp
      have heq : L.Q ((x+y : S) : Fin n → A) = L.Q x+L.Q y+2*L.h x y := by
        change L.Q ((x : Fin n → A)+y) = _
        linear_combination hp
      rw [heq]
      apply T.add_mem (T.add_mem ix iy)
      refine ⟨0, ?_⟩
      simpa using htwo (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (2 : A))
        (L.pairing_mem_scaleIdeal S x y))
    | smul r x hx ix =>
      obtain ⟨t,ht⟩ := ix
      refine ⟨r*t, ?_⟩
      change L.Q (r • (x : Fin n → A))-a*(r*t)^2 ∈ J
      rw [QuadraticMap.map_smul]
      convert J.mul_mem_left (r^2) ht using 1
      simp only [smul_eq_mul]
      ring
  rintro z ⟨x,c,hc,rfl⟩
  apply T.add_mem (hnorm x)
  refine ⟨0, ?_⟩
  simpa using htwo (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (2 : A)) hc)

/-- Weight is minimal among ideals containing 2 scale which support the
norm-generator square decomposition. -/
theorem weightIdeal_minimal {a : A} (ha : L.IsNormGenerator S a) (J : Ideal A)
    (htwo : Ideal.span {(2 : A)}*L.scaleIdeal S ≤ J)
    (happrox : ∀ z ∈ L.normGroup S, ∃ t : A, z-a*t^2 ∈ J) :
    L.weightIdeal S D.uniformizer ≤ J := by
  by_cases heq : L.weightIdeal S D.uniformizer = Ideal.span {(2 : A)}*L.scaleIdeal S
  · simpa [heq] using htwo
  by_cases ha0 : a = 0
  · have hN : L.normIdeal S = ⊥ := by rw [← ha.2,ha0]; simp
    exact (L.weightIdeal_le_normIdeal S D.uniformizer).trans (by simp [hN])
  obtain ⟨ν,u,haeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ha0 D.uniformizer_irreducible
  have hW0 : L.weightIdeal S D.uniformizer ≠ ⊥ := by
    intro hz
    have hm := L.two_mul_mem_weightIdeal S D.uniformizer
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha.1))
    rw [hz] at hm
    exact mul_ne_zero two_ne_zero ha0 hm
  obtain ⟨ω,hW⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    hW0 D.uniformizer_irreducible
  have hpar := L.weight_parity_of_ne_two_scale S D ν ω u (haeq ▸ ha) hW heq
  by_contra hn
  have hJ : J ≤ Ideal.span {D.uniformizer^(ω+1)} := by
    by_cases hJ0 : J = ⊥
    · simp [hJ0]
    obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      hJ0 D.uniformizer_irreducible
    have hωk : ω < k := by
      by_contra h
      apply hn
      rw [hW,hk,DVR.span_pow_le_span_pow_iff D.uniformizer D.uniformizer_irreducible]
      omega
    rw [hk,DVR.span_pow_le_span_pow_iff D.uniformizer D.uniformizer_irreducible]
    omega
  obtain ⟨t,ht⟩ := happrox (D.uniformizer^ω)
    (L.weightIdeal_le_normGroup S D.uniformizer (hW ▸ Ideal.mem_span_singleton_self _))
  have hv : ((ω+1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal A (D.uniformizer^ω-a*t^2) := by
    rw [← D.uniformizer_irreducible.addVal_pow (ω+1),
      IsDiscreteValuationRing.addVal_le_iff_dvd]
    exact Ideal.mem_span_singleton.mp (hJ ht)
  have hlt : IsDiscreteValuationRing.addVal A (D.uniformizer^ω) <
      IsDiscreteValuationRing.addVal A (D.uniformizer^ω-a*t^2) := by
    rw [D.uniformizer_irreducible.addVal_pow]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self ω) hv
  have hs := (IsDiscreteValuationRing.addVal A).map_sub_eq_of_lt_left hlt
  have hval : IsDiscreteValuationRing.addVal A (a*t^2) = (ω : ℕ∞) := by
    simpa only [sub_sub_cancel,D.uniformizer_irreducible.addVal_pow] using hs
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero,IsDiscreteValuationRing.addVal_zero] at hval
    exact ENat.top_ne_coe ω hval
  obtain ⟨k,v,htk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ht0 D.uniformizer_irreducible
  have hav : IsDiscreteValuationRing.addVal A (a*t^2) = ((ν+2*k : ℕ) : ℕ∞) := by
    apply IsDiscreteValuationRing.addVal_def _ (u*v^2) D.uniformizer_irreducible
    rw [haeq,htk]
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,pow_add,pow_mul]
    ring
  have hω : ν+2*k = ω := ENat.coe_inj.mp (hav.symm.trans hval)
  omega

/-- The source reverse inclusion is reduced to basis square approximation. -/
theorem weightIdeal_minimal_of_basis {ι : Type*} (b : Module.Basis ι A S)
    {a : A} (ha : L.IsNormGenerator S a) (J : Ideal A)
    (htwo : Ideal.span {(2 : A)}*L.scaleIdeal S ≤ J)
    (hb : ∀ j, ∃ t : A, L.Q (b j)-a*t^2 ∈ J) :
    L.weightIdeal S D.uniformizer ≤ J :=
  L.weightIdeal_minimal S D ha J htwo (L.squareApproximation_of_basis S b J a
    (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha.1)) htwo hb)

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The sum is bounded by norm for every integral coefficient a. -/
theorem weightBasisIdeal_le_norm {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (a : A) : L.weightBasisIdeal S b a ≤ L.fractionalNorm S := by
  apply sup_le
  · apply Finset.sum_induction (fun j : ι => QuadraticDefect.scaled
      (algebraMap A F a) (algebraMap A F (L.Q (b j))))
      (fun I : FractionalIdeal A⁰ F => I ≤ L.fractionalNorm S)
    · intro x y hx hy; exact sup_le hx hy
    · exact bot_le
    · intro j hj
      exact (QuadraticDefect.scaled_le_principal _ _).trans
        (FractionalIdeal.spanSingleton_le_iff_mem.mpr
          ((L.mem_fractionalNorm_iff S _).mpr ⟨L.Q (b j),L.norm_mem_normIdeal S (b j),rfl⟩))
  · rw [fractionalScale,fractionalNorm,← map_ofNat (algebraMap A F) 2,
      ← FractionalIdeal.coeIdeal_span_singleton,← FractionalIdeal.coeIdeal_mul]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (L.two_scaleIdeal_le_normIdeal S)

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Integrality is derived for the sum, without a generator or dyadic input. -/
theorem weightBasisIdeal_integral {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (a : A) : L.weightBasisIdeal S b a ≤ 1 :=
  (L.weightBasisIdeal_le_norm S b a).trans FractionalIdeal.coeIdeal_le_one

/-- The integral ideal corresponding to the basis-defect sum. -/
def weightBasisIntegralIdeal {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (a : A) : Ideal A :=
  Classical.choose (FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (L.weightBasisIdeal_integral S b a))

omit [IsDiscreteValuationRing A] [CharZero A] in
theorem weightBasisIntegralIdeal_coe {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (a : A) :
    (L.weightBasisIntegralIdeal S b a : FractionalIdeal A⁰ F) = L.weightBasisIdeal S b a :=
  Classical.choose_spec (FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (L.weightBasisIdeal_integral S b a))

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The basis sum has exactly the source filter excluding zero norm values. -/
theorem weightBasisIdeal_filter {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (a : A) : L.weightBasisIdeal S b a =
      (@Finset.filter ι (fun j => L.Q (b j) ≠ 0) (Classical.decPred _) Finset.univ).sum
        (fun j => QuadraticDefect.scaled (algebraMap A F a) (algebraMap A F (L.Q (b j)))) +
      FractionalIdeal.spanSingleton A⁰ (2 : F)*L.fractionalScale S := by
  classical
  unfold weightBasisIdeal
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : L.Q (b j) = 0
  · simp [h]
  · simp [h]

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- The integral candidate contains all required polar cross terms. -/
theorem two_scale_le_weightBasisIntegralIdeal {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) (a : A) :
    Ideal.span {(2 : A)}*L.scaleIdeal S ≤ L.weightBasisIntegralIdeal S b a := by
  apply (FractionalIdeal.coeIdeal_le_coeIdeal F).mp
  rw [weightBasisIntegralIdeal_coe,FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_span_singleton]
  simpa only [map_ofNat,fractionalScale] using
    (show FractionalIdeal.spanSingleton A⁰ (2 : F)*L.fractionalScale S ≤
      L.weightBasisIdeal S b a from le_sup_right)

/-- Exact missing arithmetic criterion for source eq:weight-basis-formula. -/
theorem weightBasisFormula_iff_approximation {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) :
    L.weightBasisIdeal S b a = L.fractionalWeight S D.uniformizer ↔
      ∀ j, ∃ t : A, L.Q (b j)-a*t^2 ∈ L.weightBasisIntegralIdeal S b a := by
  let J := L.weightBasisIntegralIdeal S b a
  have hJ : (J : FractionalIdeal A⁰ F) = L.weightBasisIdeal S b a :=
    L.weightBasisIntegralIdeal_coe S b a
  have htwo : Ideal.span {(2 : A)}*L.scaleIdeal S ≤ J :=
    L.two_scale_le_weightBasisIntegralIdeal S b a
  constructor
  · intro heq
    have hJW : J = L.weightIdeal S D.uniformizer := by
      apply FractionalIdeal.coeIdeal_injective (K := F)
      exact hJ.trans heq
    intro j
    obtain ⟨t,w,hw,hq⟩ := (L.normGroupDecomposition_of_generator S D ha (L.Q (b j))).mp
      ⟨b j,0,by simp,by simp⟩
    refine ⟨t, ?_⟩
    change L.Q (b j)-a*t^2 ∈ J
    rw [hJW,hq,add_sub_cancel_left]
    exact hw
  · intro hb
    apply le_antisymm (L.weightBasisIdeal_le_weight S D b ha)
    have hm := L.weightIdeal_minimal_of_basis S D b ha J htwo hb
    change (L.weightIdeal S D.uniformizer : FractionalIdeal A⁰ F) ≤ _
    rw [← hJ]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hm


/-- The zero norm-generator boundary already satisfies the full basis formula. -/
theorem weightBasisFormula_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    (ha : L.IsNormGenerator S 0) :
    L.weightBasisIdeal S b 0 = L.fractionalWeight S D.uniformizer := by
  have hN : L.fractionalNorm S = 0 := by
    rw [fractionalNorm,← ha.2]
    simp
  have hB : L.weightBasisIdeal S b 0 = 0 :=
    le_antisymm (by simpa only [hN] using L.weightBasisIdeal_le_norm S b 0) bot_le
  have hW : L.fractionalWeight S D.uniformizer = 0 :=
    le_antisymm (by simpa only [hN] using L.fractionalWeight_le_norm S D.uniformizer) bot_le
  rw [hB,hW]

/-- Exact source equality criterion in the integral candidate quotient. -/
theorem weightBasisFormula_iff_quotient {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) :
    L.weightBasisIdeal S b a = L.fractionalWeight S D.uniformizer ↔
      ∀ j, ∃ t : A ⧸ L.weightBasisIntegralIdeal S b a,
        Ideal.Quotient.mk (L.weightBasisIntegralIdeal S b a) (L.Q (b j)) =
        Ideal.Quotient.mk (L.weightBasisIntegralIdeal S b a) a * t^2 := by
  rw [L.weightBasisFormula_iff_approximation S D b ha]
  simp_rw [LocalDensityMass.BasedLattice.squareApproximation_iff_quotient]

omit [IsDiscreteValuationRing A] in
/-- A nonzero norm generator makes the candidate ideal nonzero. -/
theorem weightBasisIntegralIdeal_ne_bot {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0) :
    L.weightBasisIntegralIdeal S b a ≠ ⊥ := by
  have hm : 2*a ∈ L.weightBasisIntegralIdeal S b a :=
    L.two_scale_le_weightBasisIntegralIdeal S b a (Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (2 : A))
      (L.normIdeal_le_scaleIdeal S (L.normGroup_le_normIdeal S ha.1)))
  intro h
  rw [h] at hm
  exact mul_ne_zero two_ne_zero ha0 hm

include D in
/-- These square equations are genuinely finite for a nonzero norm generator. -/
theorem weightBasisIntegralQuotient_finite {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0) :
    Finite (A ⧸ L.weightBasisIntegralIdeal S b a) := by
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (L.weightBasisIntegralIdeal_ne_bot S b ha ha0) D.uniformizer_irreducible
  rw [hk]
  exact D.quotient_finite k


end LocalDensityMass.BasedLattice
