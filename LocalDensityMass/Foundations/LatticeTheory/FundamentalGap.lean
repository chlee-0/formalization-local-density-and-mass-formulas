import LocalDensityMass.Foundations.LocalFields.SignedValuation
import LocalDensityMass.Invariants.DefectApproximation

/-! The source fundamental-gap expression and norm-generator changes.
No Jordan splitting or completeness assertion is encoded in these carriers. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.QuadraticDefect
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
variable (π : A) (hπ : Irreducible π)

include π hπ in
/-- A perturbation in a nonzero fractional ideal preserves defect modulo that ideal. -/
theorem ideal_add_mod (x c : F) (K : FractionalIdeal A⁰ F)
    (hK : K ≠ 0) (hc : c ∈ K) :
    ideal (A := A) (x+c) + K = ideal x + K := by
  have step (x c : F) (hc : c ∈ K) : ideal (A := A) (x+c) ≤ ideal x + K := by
    have hne : ideal (A := A) x + K ≠ 0 := by
      intro h
      apply hK
      exact le_antisymm (h ▸ (show K ≤ ideal (A := A) x + K from le_sup_right)) bot_le
    obtain ⟨z,hz⟩ := exists_error_le π hπ x (ideal x + K) hne le_sup_left
    apply (ideal_le_error (A := A) (x+c) z).trans
    apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
    have he := hz (FractionalIdeal.mem_spanSingleton_self A⁰ (x-z^2))
    have hm : c ∈ ideal (A := A) x + K := (show K ≤ ideal (A := A) x + K from le_sup_right) hc
    change x + c - z^2 ∈ (show Submodule A F from (ideal (A := A) x + K))
    simpa only [sub_add_eq_add_sub] using
      (show Submodule A F from (ideal (A := A) x + K)).add_mem he hm
  apply le_antisymm
  · exact sup_le (step x c hc) le_sup_right
  · have h := step (x+c) (-c) ((show Submodule A F from K).neg_mem hc)
    simp only [add_neg_cancel_right] at h
    exact sup_le h le_sup_right

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- An integral unit generates the unit fractional ideal. -/
theorem span_algebraMap_unit (u : Aˣ) :
    FractionalIdeal.spanSingleton A⁰ (algebraMap A F (u : A)) = 1 := by
  rw [← FractionalIdeal.coeIdeal_span_singleton]
  have h : Ideal.span {(u : A)} = ⊤ := Ideal.span_singleton_eq_top.mpr u.isUnit
  rw [h, FractionalIdeal.coeIdeal_top]

/-- Integral unit square factors preserve the defect ideal. -/
theorem ideal_unit_square (x : F) (u : Aˣ) :
    ideal (A := A) (x*(algebraMap A F (u : A))^2) = ideal x := by
  have hu : algebraMap A F (u : A) ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective A F).ne u.ne_zero
  rw [ideal_square_mul x _ hu, ← map_pow,
    show (u : A)^2 = ((u^2 : Aˣ) : A) by simp,
    span_algebraMap_unit, one_mul]

include π hπ in
theorem ideal_unit_square_add_mod (x c : F) (u : Aˣ)
    (K : FractionalIdeal A⁰ F) (hK : K ≠ 0) (hc : c ∈ K) :
    ideal (A := A) (x*(algebraMap A F (u : A))^2+c) + K = ideal x + K := by
  rw [ideal_add_mod π hπ _ c K hK hc, ideal_unit_square]
end LocalDensityMass.QuadraticDefect

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (D : LocalDensityMass.DyadicBase A κ)

/-- Outside the weight-equals-norm case, changing a norm generator uses a unit square. -/
theorem normGenerator_unit_square {S : Submodule A (Fin n → A)} {a a' : A}
    (ha : L.IsNormGenerator S a) (ha' : L.IsNormGenerator S a') (ha0 : a ≠ 0)
    (hWN : L.weightIdeal S D.uniformizer ≠ L.normIdeal S) :
    ∃ u : Aˣ, ∃ w ∈ L.weightIdeal S D.uniformizer, a' = a*(u : A)^2+w := by
  obtain ⟨t,w,hw,heq⟩ :=
    (L.normGroupDecomposition_of_generator S D ha a').mp ha'.1
  have hwN : w ∈ Ideal.span {a} := ha.2.symm ▸ (L.weightIdeal_le_normIdeal S _ hw)
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hwN
  have hdnu : ¬ IsUnit d := by
    intro hdu
    apply hWN
    apply le_antisymm (L.weightIdeal_le_normIdeal S _)
    rw [← ha.2]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    obtain ⟨v,hv⟩ := hdu
    have hm := (L.weightIdeal S D.uniformizer).mul_mem_left ((v⁻¹ : Aˣ) : A) hw
    rw [hd, ← hv] at hm
    simpa [mul_assoc] using hm
  have hp : IsUnit (t^2+d) := by
    have hdiv : a' ∣ a := Ideal.mem_span_singleton.mp
      (ha'.2.symm ▸ (ha.2 ▸ Ideal.mem_span_singleton_self a))
    obtain ⟨c,hc⟩ := hdiv
    have he : (t^2+d)*c = 1 := by
      apply mul_left_cancel₀ ha0
      calc
        a*((t^2+d)*c) = a'*c := by rw [heq,hd]; ring
        _ = a := hc.symm
        _ = a*1 := by rw [mul_one]
    exact isUnit_iff_dvd_one.mpr ⟨c,he.symm⟩
  have ht2 : IsUnit (t^2) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hp).resolve_right hdnu
  have ht : IsUnit t := by simpa using ht2
  obtain ⟨u,hu⟩ := ht
  exact ⟨u,w,hw,hu ▸ heq⟩

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- A norm generator spans the transported norm ideal. -/
theorem normGenerator_fractional_span {S : Submodule A (Fin n → A)} {a : A}
    (ha : L.IsNormGenerator S a) :
    FractionalIdeal.spanSingleton A⁰ (algebraMap A F a) = L.fractionalNorm S := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, ha.2]
  rfl

/-- Changing one generator preserves the product defect modulo the weight threshold. -/
theorem defect_product_generator_change {S T : Submodule A (Fin n → A)} {a a' b : A}
    (ha : L.IsNormGenerator S a) (ha' : L.IsNormGenerator S a')
    (hb : L.IsNormGenerator T b) (ha0 : a ≠ 0)
    (K : FractionalIdeal A⁰ F) (hK : K ≠ 0)
    (hWK : L.fractionalNorm T * L.fractionalWeight S D.uniformizer ≤ K) :
    QuadraticDefect.ideal (A := A) (algebraMap A F (a'*b)) + K =
      QuadraticDefect.ideal (algebraMap A F (a*b)) + K := by
  by_cases hWN : L.weightIdeal S D.uniformizer = L.normIdeal S
  · have bound {c : A} (hc : L.IsNormGenerator S c) :
        QuadraticDefect.ideal (A := A) (algebraMap A F (c*b)) ≤ K := by
      apply (QuadraticDefect.ideal_le_principal _).trans
      rw [map_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
        L.normGenerator_fractional_span hc, L.normGenerator_fractional_span hb, mul_comm]
      simpa only [fractionalWeight, fractionalNorm, hWN] using hWK
    exact (sup_eq_right.mpr (bound ha')).trans (sup_eq_right.mpr (bound ha)).symm
  · obtain ⟨u,w,hw,heq⟩ := L.normGenerator_unit_square D ha ha' ha0 hWN
    have hwb : algebraMap A F (w*b) ∈ K := by
      apply hWK
      exact FractionalIdeal.mul_mem_mul
        ((L.normGenerator_fractional_span hb) ▸ FractionalIdeal.mem_spanSingleton_self A⁰ _)
        ((FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w,hw,rfl⟩) |> fun h => by
          simpa only [fractionalWeight, map_mul, mul_comm] using h
    have heqF : algebraMap A F (a'*b) =
        algebraMap A F (a*b)*(algebraMap A F (u : A))^2+algebraMap A F (w*b) := by
      rw [heq]; simp only [map_mul,map_add,map_pow]; ring
    rw [heqF]
    exact QuadraticDefect.ideal_unit_square_add_mod D.uniformizer D.uniformizer_irreducible
      _ _ u K hK hwb

/-- Canonical weight threshold for the even fundamental-gap branch. -/
def fundamentalThreshold (S T : Submodule A (Fin n → A)) (H : FractionalIdeal A⁰ F) :
    FractionalIdeal A⁰ F :=
  L.fractionalNorm S * L.fractionalWeight T D.uniformizer +
    L.fractionalNorm T * L.fractionalWeight S D.uniformizer + H

/-- The even branch uses the all-field defect and canonical ideal products. -/
def fundamentalEven (S T : Submodule A (Fin n → A)) (a b : A)
    (H : FractionalIdeal A⁰ F) : FractionalIdeal A⁰ F :=
  QuadraticDefect.ideal (algebraMap A F (a*b)) + L.fundamentalThreshold D S T H

/-- Both norm generators may be changed independently. -/
theorem fundamentalEven_generator_independent {S T : Submodule A (Fin n → A)}
    {a a' b b' : A} (ha : L.IsNormGenerator S a) (ha' : L.IsNormGenerator S a')
    (hb : L.IsNormGenerator T b) (hb' : L.IsNormGenerator T b')
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (H : FractionalIdeal A⁰ F) (hH : H ≠ 0) :
    L.fundamentalEven D S T a' b' H = L.fundamentalEven D S T a b H := by
  let K := L.fundamentalThreshold D S T H
  have hK : K ≠ 0 := by
    intro h
    apply hH
    exact le_antisymm (h ▸ (show H ≤ K from le_sup_right)) bot_le
  have hs : L.fractionalNorm T * L.fractionalWeight S D.uniformizer ≤ K :=
    le_sup_of_le_left le_sup_right
  have ht : L.fractionalNorm S * L.fractionalWeight T D.uniformizer ≤ K :=
    le_sup_of_le_left le_sup_left
  change QuadraticDefect.ideal (algebraMap A F (a'*b')) + K =
    QuadraticDefect.ideal (algebraMap A F (a*b)) + K
  calc
    _ = QuadraticDefect.ideal (algebraMap A F (a*b')) + K :=
      L.defect_product_generator_change D ha ha' hb' ha0 K hK hs
    _ = QuadraticDefect.ideal (algebraMap A F (a*b)) + K := by
      simpa only [mul_comm] using
        L.defect_product_generator_change D hb hb' ha hb0 K hK ht

/-- The dyadic threshold in the paper’s even branch. -/
def fundamentalDyadicThreshold (r s : ℕ) : FractionalIdeal A⁰ F :=
  FractionalIdeal.spanSingleton A⁰
    (algebraMap A F (2*D.uniformizer^((L.canonicalNormExponent D.uniformizer
      D.uniformizer_irreducible r + L.canonicalNormExponent D.uniformizer
      D.uniformizer_irreducible s)/2+r)))

theorem fundamentalDyadicThreshold_ne_zero (r s : ℕ) :
    L.fundamentalDyadicThreshold D r s ≠ 0 := by
  rw [fundamentalDyadicThreshold, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← map_zero (algebraMap A F)]
  apply (IsFractionRing.injective A F).ne
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ D.uniformizer_irreducible.ne_zero)

/-- Source eq:jordan-fundamental-ideal, before choosing the occurring Jordan scales.
It is defined for all pairs; source use requires consecutive occurring r<s. -/
def fundamentalGapWithGenerators (r s : ℕ) (a b : A) : FractionalIdeal A⁰ F :=
  FractionalIdeal.spanSingleton A⁰ ((algebraMap A F D.uniformizer)^(-(2*r : ℤ))) *
    if (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible r +
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s)%2 = 1 then
      FractionalIdeal.spanSingleton A⁰ (algebraMap A F (a*b))
    else L.fundamentalEven D (L.pairingLattice D.uniformizer r)
      (L.pairingLattice D.uniformizer s) a b (L.fundamentalDyadicThreshold D r s)

/-- The expression is independent of both A_i norm generators. -/
theorem fundamentalGap_generator_independent (r s : ℕ) {a a' b b' : A}
    (ha : L.IsNormGenerator (L.pairingLattice D.uniformizer r) a)
    (ha' : L.IsNormGenerator (L.pairingLattice D.uniformizer r) a')
    (hb : L.IsNormGenerator (L.pairingLattice D.uniformizer s) b)
    (hb' : L.IsNormGenerator (L.pairingLattice D.uniformizer s) b') :
    L.fundamentalGapWithGenerators D r s a' b' =
      L.fundamentalGapWithGenerators D r s a b := by
  unfold fundamentalGapWithGenerators
  split_ifs
  · simp only [map_mul]
    rw [
      L.normGenerator_fractional_span ha', L.normGenerator_fractional_span hb',
      L.normGenerator_fractional_span ha, L.normGenerator_fractional_span hb]
  · rw [L.fundamentalEven_generator_independent D ha ha' hb hb'
      (ha.ne_zero L _ (L.pairingLattice_normIdeal_ne_bot D.uniformizer_irreducible.ne_zero r))
      (hb.ne_zero L _ (L.pairingLattice_normIdeal_ne_bot D.uniformizer_irreducible.ne_zero s))
      _ (L.fundamentalDyadicThreshold_ne_zero D r s)]

/-- Canonical choice of the generator-independent gap expression. -/
def fundamentalGap (r s : ℕ) : FractionalIdeal A⁰ F :=
  L.fundamentalGapWithGenerators D r s
    (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible r)
    (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible s)

theorem fundamentalGap_eq (r s : ℕ) {a b : A}
    (ha : L.IsNormGenerator (L.pairingLattice D.uniformizer r) a)
    (hb : L.IsNormGenerator (L.pairingLattice D.uniformizer s) b) :
    L.fundamentalGap D r s = L.fundamentalGapWithGenerators D r s a b :=
  L.fundamentalGap_generator_independent D r s ha
    (L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible r) hb
    (L.canonicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible s)

/-- The normalization gives exactly the two source ideal branches. -/
theorem fundamentalGap_normalization (r s : ℕ) {a b : A}
    (ha : L.IsNormGenerator (L.pairingLattice D.uniformizer r) a)
    (hb : L.IsNormGenerator (L.pairingLattice D.uniformizer s) b) :
    FractionalIdeal.spanSingleton A⁰ ((algebraMap A F D.uniformizer)^(2*r)) *
      L.fundamentalGap D r s =
    if (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible r +
        L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s)%2 = 1 then
      FractionalIdeal.spanSingleton A⁰ (algebraMap A F (a*b))
    else QuadraticDefect.ideal (algebraMap A F (a*b)) +
      (FractionalIdeal.spanSingleton A⁰ (algebraMap A F a) *
        L.fractionalWeight (L.pairingLattice D.uniformizer s) D.uniformizer +
      FractionalIdeal.spanSingleton A⁰ (algebraMap A F b) *
        L.fractionalWeight (L.pairingLattice D.uniformizer r) D.uniformizer +
      L.fundamentalDyadicThreshold D r s) := by
  have hπF : algebraMap A F D.uniformizer ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne D.uniformizer_irreducible.ne_zero
  have hcancel : FractionalIdeal.spanSingleton A⁰ ((algebraMap A F D.uniformizer)^(2*r)) *
      FractionalIdeal.spanSingleton A⁰ ((algebraMap A F D.uniformizer)^(-(2*r : ℤ))) = 1 := by
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
    have he : (-(2*r : ℤ)) = -((2*r : ℕ) : ℤ) := by simp
    rw [he,zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hπF),
      FractionalIdeal.spanSingleton_one]
  rw [L.fundamentalGap_eq D r s ha hb, fundamentalGapWithGenerators, ← mul_assoc, hcancel, one_mul]
  split_ifs
  · rfl
  · rw [fundamentalEven, fundamentalThreshold,
      L.normGenerator_fractional_span ha, L.normGenerator_fractional_span hb]

/-- The gap ideal is nonzero in both parity branches. -/
theorem fundamentalGap_ne_zero (r s : ℕ) : L.fundamentalGap D r s ≠ 0 := by
  have hπF : algebraMap A F D.uniformizer ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne D.uniformizer_irreducible.ne_zero
  unfold fundamentalGap fundamentalGapWithGenerators
  apply mul_ne_zero
  · rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact zpow_ne_zero _ hπF
  · split_ifs
    · rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff, ← map_zero (algebraMap A F)]
      exact (IsFractionRing.injective A F).ne (mul_ne_zero
        (L.canonicalNormGenerator_ne_zero D.uniformizer D.uniformizer_irreducible r)
        (L.canonicalNormGenerator_ne_zero D.uniformizer D.uniformizer_irreducible s))
    · intro h
      apply L.fundamentalDyadicThreshold_ne_zero D r s
      exact le_antisymm (h ▸ (show L.fundamentalDyadicThreshold D r s ≤
        L.fundamentalEven D (L.pairingLattice D.uniformizer r)
          (L.pairingLattice D.uniformizer s)
          (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible r)
          (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible s)
          (L.fundamentalDyadicThreshold D r s) from le_sup_of_le_right le_sup_right)) bot_le

/-- Signed gap exponent, with the paper’s negative shift retained. -/
def fundamentalGapValue (r s : ℕ) : WithTop ℤ :=
  DVR.fractionalValue D.uniformizer D.uniformizer_irreducible (L.fundamentalGap D r s)

/-- The gap value is finite; square defects may still be infinite individually. -/
theorem fundamentalGapValue_ne_top (r s : ℕ) : L.fundamentalGapValue D r s ≠ ⊤ := by
  obtain ⟨x,hx⟩ := (FractionalIdeal.isPrincipal_iff (L.fundamentalGap D r s)).mp inferInstance
  have hx0 : x ≠ 0 := by
    intro h
    apply L.fundamentalGap_ne_zero D r s
    rw [hx,h,FractionalIdeal.spanSingleton_zero]
  rw [fundamentalGapValue, DVR.fractionalValue_generator _ _ _ x hx, ne_eq, DVR.value_eq_top_iff]
  exact hx0

/-- The source negative shift is ordinary integer addition, including an infinite branch. -/
theorem fundamentalGapValue_shift (r s : ℕ) :
    L.fundamentalGapValue D r s = ((Int.neg (2*r : ℤ)) : WithTop ℤ) +
      DVR.fractionalValue D.uniformizer D.uniformizer_irreducible
        (if (L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible r +
            L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s)%2 = 1 then
          FractionalIdeal.spanSingleton A⁰ (algebraMap A F
            (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible r *
             L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible s))
        else L.fundamentalEven D (L.pairingLattice D.uniformizer r)
          (L.pairingLattice D.uniformizer s)
          (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible r)
          (L.canonicalNormGenerator D.uniformizer D.uniformizer_irreducible s)
          (L.fundamentalDyadicThreshold D r s)) := by
  rw [fundamentalGapValue, fundamentalGap, fundamentalGapWithGenerators,
    DVR.fractionalValue_mul, DVR.fractionalValue_principal, DVR.value_uniformizer_zpow]
  rfl

end LocalDensityMass.BasedLattice
