import LocalDensityMass.Lattice.WeightBasis
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! Square approximation at a nonzero ideal threshold, using the all-field defect intersection and the discrete DVR ideal gap. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.QuadraticDefect
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
variable (π : A) (hπ : Irreducible π)

include hπ in
/-- A fractional ideal exceeding A contains π⁻¹. -/
theorem inv_uniformizer_mem_of_not_le_one (M : FractionalIdeal A⁰ F) (hM : ¬M ≤ 1) :
    (algebraMap A F π)⁻¹ ∈ M := by
  obtain ⟨b,I,hb,hMI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul M
  have hbF : algebraMap A F b ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hb
  have hI0 : I ≠ ⊥ := by
    intro h
    apply hM
    rw [hMI,h]
    simp
  obtain ⟨k,hIk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI0 hπ
  obtain ⟨ν,u,hbν⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  have hkν : k < ν := by
    by_contra hn
    have hIb : I ≤ Ideal.span {b} := by
      rw [hIk,hbν,Ideal.span_singleton_mul_left_unit u.isUnit,
        DVR.span_pow_le_span_pow_iff π hπ]
      omega
    apply hM
    calc
      M ≤ FractionalIdeal.spanSingleton A⁰ (algebraMap A F b)⁻¹ *
          (Ideal.span {b} : FractionalIdeal A⁰ F) := by
        rw [hMI]
        exact mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hIb) _
      _ = 1 := by rw [FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton,inv_mul_cancel₀ hbF,
        FractionalIdeal.spanSingleton_one]
  let c : A := (u : A)*π^(ν-1)
  have hc : c ∈ I := by
    rw [hIk]
    exact (Ideal.span {π^k}).mul_mem_left (u : A)
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow π (by omega)))
  have hπc : π*c = b := by
    dsimp [c]
    rw [hbν]
    have hν : ν-1+1 = ν := by omega
    calc
      π*((u : A)*π^(ν-1)) = (u : A)*π^(ν-1+1) := by rw [pow_succ]; ring
      _ = (u : A)*π^ν := by rw [hν]
  rw [hMI,FractionalIdeal.mem_singleton_mul]
  refine ⟨algebraMap A F c,(FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨c,hc,rfl⟩,?_⟩
  have hπF : algebraMap A F π ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hπ.ne_zero
  have heq : algebraMap A F π * algebraMap A F c = algebraMap A F b := by
    rw [← map_mul,hπc]
  field_simp
  exact heq.symm

include hπ in
/-- The immediate fractional ideal above K lies in any ideal not contained in K. -/
theorem fractional_gap (E K : FractionalIdeal A⁰ F) (hK : K ≠ 0) (hEK : ¬E ≤ K) :
    FractionalIdeal.spanSingleton A⁰ (algebraMap A F π)⁻¹ * K ≤ E := by
  obtain ⟨r,hr⟩ := (FractionalIdeal.isPrincipal_iff K).mp inferInstance
  have hr0 : r ≠ 0 := by intro h; apply hK; rw [hr,h]; simp
  let M : FractionalIdeal A⁰ F := FractionalIdeal.spanSingleton A⁰ r⁻¹ * E
  have hM : ¬M ≤ 1 := by
    intro h
    apply hEK
    have heq : FractionalIdeal.spanSingleton A⁰ r * M = E := by
      dsimp [M]
      rw [← mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hr0,FractionalIdeal.spanSingleton_one,one_mul]
    rw [← heq,hr]
    simpa only [mul_one] using mul_le_mul_right h (FractionalIdeal.spanSingleton A⁰ r)
  have hm := inv_uniformizer_mem_of_not_le_one π hπ M hM
  obtain ⟨v,hv,hvEq⟩ := FractionalIdeal.mem_singleton_mul.mp hm
  rw [hr,FractionalIdeal.spanSingleton_mul_spanSingleton]
  apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
  have heq : (algebraMap A F π)⁻¹*r = v := by
    rw [hvEq]
    field_simp
  exact heq ▸ hv

include π hπ in
/-- The defect intersection supplies an approximation at every nonzero threshold. -/
theorem exists_error_le (x : F) (K : FractionalIdeal A⁰ F) (hK : K ≠ 0)
    (hD : ideal (A := A) x ≤ K) :
    ∃ z : F, FractionalIdeal.spanSingleton A⁰ (x-z^2) ≤ K := by
  by_contra hn
  push_neg at hn
  have hgap : FractionalIdeal.spanSingleton A⁰ (algebraMap A F π)⁻¹ * K ≤ K :=
    ((le_ideal_iff _ x).mpr (fun z => fractional_gap π hπ _ K hK (hn z))).trans hD
  obtain ⟨r,hr⟩ := (FractionalIdeal.isPrincipal_iff K).mp inferInstance
  have hr0 : r ≠ 0 := by intro h; apply hK; rw [hr,h]; simp
  have hm : (algebraMap A F π)⁻¹*r ∈ K := hgap
    (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (hr ▸ FractionalIdeal.mem_spanSingleton_self _ _))
  rw [hr,FractionalIdeal.mem_spanSingleton] at hm
  obtain ⟨c,hc⟩ := hm
  simp only [Algebra.smul_def] at hc
  have hcF : algebraMap A F c = (algebraMap A F π)⁻¹ := mul_right_cancel₀ hr0 hc
  have hπF : algebraMap A F π ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hπ.ne_zero
  have hcπ : c*π = 1 := IsFractionRing.injective A F (by
    rw [map_mul,map_one,hcF,inv_mul_cancel₀ hπF])
  exact hπ.not_isUnit (isUnit_iff_dvd_one.mpr ⟨c,by rw [mul_comm,hcπ]⟩)

/-- An integral square in the fraction field has an integral square root. -/
theorem exists_integral_of_square {z : F} (hz : z^2 ∈ (1 : FractionalIdeal A⁰ F)) :
    ∃ t : A, algebraMap A F t = z := by
  obtain ⟨c,hc⟩ := (FractionalIdeal.mem_one_iff A⁰).mp hz
  apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (show 0 < 2 by decide)
  rw [← hc]
  exact isIntegral_algebraMap

include π hπ in
/-- A scaled defect bound yields an integral square approximation modulo J. -/
theorem exists_integral_error (a q : A) (ha : a ≠ 0) (J : Ideal A) (hJ : J ≠ ⊥)
    (hq : q ∈ Ideal.span {a}) (hJa : J ≤ Ideal.span {a})
    (hs : scaled (algebraMap A F a) (algebraMap A F q) ≤ (J : FractionalIdeal A⁰ F)) :
    ∃ t : A, q-a*t^2 ∈ J := by
  have haF : algebraMap A F a ≠ 0 := by simpa using (IsFractionRing.injective A F).ne ha
  let K : FractionalIdeal A⁰ F :=
    FractionalIdeal.spanSingleton A⁰ (algebraMap A F a)⁻¹ * (J : FractionalIdeal A⁰ F)
  have hrecover : FractionalIdeal.spanSingleton A⁰ (algebraMap A F a)*K =
      (J : FractionalIdeal A⁰ F) := by
    dsimp [K]
    rw [← mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ haF,FractionalIdeal.spanSingleton_one,one_mul]
  have hK : K ≠ 0 := by
    intro h
    apply hJ
    apply (FractionalIdeal.coeIdeal_eq_zero (K := F)).mp
    rw [← hrecover,h,mul_zero]
  have hD : ideal (A := A) (algebraMap A F q / algebraMap A F a) ≤ K := by
    have heq : FractionalIdeal.spanSingleton A⁰ (algebraMap A F a)⁻¹ *
        scaled (algebraMap A F a) (algebraMap A F q) =
          ideal (A := A) (algebraMap A F q / algebraMap A F a) := by
      rw [scaled,← mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ haF,FractionalIdeal.spanSingleton_one,one_mul]
    rw [← heq]
    exact mul_le_mul_right hs _
  have hKone : K ≤ 1 := by
    calc
      K ≤ FractionalIdeal.spanSingleton A⁰ (algebraMap A F a)⁻¹ *
          (Ideal.span {a} : FractionalIdeal A⁰ F) :=
        mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hJa) _
      _ = 1 := by rw [FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton,inv_mul_cancel₀ haF,
        FractionalIdeal.spanSingleton_one]
  obtain ⟨z,hz⟩ := exists_error_le π hπ _ K hK hD
  have he : algebraMap A F q / algebraMap A F a-z^2 ∈ K :=
    hz (FractionalIdeal.mem_spanSingleton_self _ _)
  have hqone : algebraMap A F q / algebraMap A F a ∈ (1 : FractionalIdeal A⁰ F) := by
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hq
    apply (FractionalIdeal.mem_one_iff A⁰).mpr
    refine ⟨c, ?_⟩
    rw [hc,map_mul]
    field_simp
  have hz2 : z^2 ∈ (1 : FractionalIdeal A⁰ F) := by
    change z^2 ∈ (show Submodule A F from (1 : FractionalIdeal A⁰ F))
    have hsub := (show Submodule A F from (1 : FractionalIdeal A⁰ F)).sub_mem hqone (hKone he)
    rwa [sub_sub_cancel] at hsub
  obtain ⟨t,ht⟩ := exists_integral_of_square hz2
  have hm : algebraMap A F a*(algebraMap A F q / algebraMap A F a-z^2) ∈
      (J : FractionalIdeal A⁰ F) := hrecover ▸
    FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) he
  have herr : algebraMap A F a*(algebraMap A F q / algebraMap A F a-z^2) =
      algebraMap A F (q-a*t^2) := by
    rw [← ht,map_sub,map_mul,map_pow]
    field_simp
  rw [herr,FractionalIdeal.mem_coeIdeal] at hm
  obtain ⟨c,hc,hcq⟩ := hm
  exact ⟨t,(IsFractionRing.injective A F hcq) ▸ hc⟩

end LocalDensityMass.QuadraticDefect

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (S : Submodule A (Fin n → A))
variable (D : LocalDensityMass.DyadicBase A κ)

include D in
/-- Every basis norm has a square approximation modulo the basis-defect sum. -/
theorem weightBasis_square_approximation {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0) (j : ι) :
    ∃ t : A, L.Q (b j)-a*t^2 ∈ L.weightBasisIntegralIdeal S b a := by
  apply QuadraticDefect.exists_integral_error (F := F) D.uniformizer D.uniformizer_irreducible a _ ha0
    _ (L.weightBasisIntegralIdeal_ne_bot S b ha ha0)
  · rw [ha.2]
    exact L.norm_mem_normIdeal S (b j)
  · apply (FractionalIdeal.coeIdeal_le_coeIdeal F).mp
    rw [L.weightBasisIntegralIdeal_coe S b a]
    simpa only [fractionalNorm,← ha.2] using L.weightBasisIdeal_le_norm S b a
  · rw [L.weightBasisIntegralIdeal_coe S b a]
    unfold weightBasisIdeal
    apply le_trans ?_ le_sup_left
    classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact le_sup_right

/-- Source eq:weight-basis-formula for the integral submodule,
any finite A-basis and every norm generator. -/
theorem weightBasisFormula {ι : Type*} [Fintype ι] (b : Module.Basis ι A S)
    {a : A} (ha : L.IsNormGenerator S a) :
    L.fractionalWeight S D.uniformizer = L.weightBasisIdeal S b a := by
  by_cases ha0 : a = 0
  · subst a
    exact (L.weightBasisFormula_zero S D b ha).symm
  · exact ((L.weightBasisFormula_iff_approximation S D b ha).mpr
      (L.weightBasis_square_approximation S D b ha ha0)).symm

include D in
/-- The congruence equations admit solutions over the indicated ideal. -/
theorem weightBasisQuotient_square_solvable {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A S) {a : A} (ha : L.IsNormGenerator S a) :
    ∀ j, ∃ t : A ⧸ L.weightBasisIntegralIdeal S b a,
      Ideal.Quotient.mk (L.weightBasisIntegralIdeal S b a) (L.Q (b j)) =
      Ideal.Quotient.mk (L.weightBasisIntegralIdeal S b a) a * t^2 :=
  (L.weightBasisFormula_iff_quotient S D b ha).mp (L.weightBasisFormula S D b ha).symm

/-- The formula on every canonical A_i with its derived generator. -/
theorem canonicalWeightBasisFormula (i : ℕ) :
    L.fractionalWeight (L.pairingLattice D.uniformizer i) D.uniformizer =
      L.weightBasisIdeal (L.pairingLattice D.uniformizer i)
        (LocalDensityMass.BasedLattice.invariantBasis (L.pairingLattice D.uniformizer i))
        (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible i) :=
  L.weightBasisFormula (L.pairingLattice D.uniformizer i) D _
    (L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible i)

end LocalDensityMass.BasedLattice
