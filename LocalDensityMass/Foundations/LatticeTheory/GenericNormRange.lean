import LocalDensityMass.Lattice.GenericPairingRange
import LocalDensityMass.Foundations.LatticeTheory.NormDivisibility
import LocalDensityMass.Foundations.CotangentTheory.NormTensorDerivation
import LocalDensityMass.Lattice.NormLatticeAdaptedBasisExists
import LocalDensityMass.Lattice.UnramifiedNormLattice
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The adapted A-basis norm criterion at the generic stalk.
The receiving residue field need not be finite or perfect. The adapted basis
is chosen over the A. No receiving basis or range law is supplied. -/
noncomputable section
open TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
section OriginalCoefficients
variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

private abbrev normCoeffValue (a : A) : ℕ∞ :=
  DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))

private theorem normCoeff_value_unit (u : Aˣ) (p : ℕ) :
    normCoeffValue D ((u : A) * D.uniformizer ^ p) = (p : ℕ∞) := by
  dsimp only [normCoeffValue]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, DVR.idealExponent_span_pow]

private theorem normCoeff_value_ge (T : ℕ) (a : A) :
    (T : ℕ∞) ≤ normCoeffValue D a ↔ D.uniformizer ^ T ∣ a := by
  dsimp only [normCoeffValue]
  rw [← DVR.idealExponent_span_pow D.uniformizer D.uniformizer_irreducible T,
    DVR.idealExponent_le_iff, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_span_singleton]

private theorem normCoeff_bounded_unit (T : ℕ) (u : Aˣ) (p : ℕ) :
    (min (normCoeffValue D ((u : A) * D.uniformizer ^ p)) (T : ℕ∞)).toNat = min p T := by
  rw [normCoeff_value_unit D u p]
  by_cases hp : p ≤ T
  · have hc : (p : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hp
    simp [min_eq_left hp, min_eq_left hc]
  · have ht : T ≤ p := by omega
    have hc : (T : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast ht
    simp [min_eq_right ht, min_eq_right hc]
end OriginalCoefficients

section ActualPrime
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)
local notation "pR" => algebraMap A Rₚ D.uniformizer
local notation "coeff" => algebraMap A Rₚ

private theorem normRange_pi_ne_zero : pR ≠ 0 := by
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  intro hz
  exact D.uniformizer_irreducible.ne_zero
    ((FaithfulSMul.algebraMap_injective A Rₚ) (hz.trans (map_zero _).symm))

include hm hq in
private theorem normRange_power_shift (T p : ℕ) (z : Rₚ) :
    pR ^ T ∣ pR ^ p * z ↔ pR ^ (T - p) ∣ z := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  by_cases hp : p ≤ T
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero p (L.normRange_pi_ne_zero D m q))]
  · have ht : T ≤ p := by omega
    have hd : pR ^ T ∣ pR ^ p * z := dvd_mul_of_dvd_left (pow_dvd_pow pR ht) z
    simp [Nat.sub_eq_zero_of_le ht, hd]

private theorem normRange_threshold (i : ℕ) (z : Rₚ) :
    (2 * pR ^ i) ∣ z ↔ pR ^ (D.ramificationIndex + i) ∣ z := by
  have he : (2 : Rₚ) * pR ^ i =
      coeff (D.twoUnit : A) * pR ^ (D.ramificationIndex + i) := by
    calc
      (2 : Rₚ) * pR ^ i = coeff ((2 : A) * D.uniformizer ^ i) := by
        simp only [map_mul, map_ofNat, map_pow]
      _ = coeff ((D.twoUnit : A) * D.uniformizer ^ (D.ramificationIndex + i)) := by
        congr 1
        rw [D.two_eq, pow_add]
        ring
      _ = coeff (D.twoUnit : A) * pR ^ (D.ramificationIndex + i) := by
        rw [map_mul, map_pow]
  rw [he, IsUnit.mul_left_dvd (D.twoUnit.isUnit.map (algebraMap A Rₚ))]

include hm hq in
private theorem normRange_unit_power_term (T p : ℕ) (u : Aˣ) (x : Rₚ) :
    pR ^ T ∣ x ^ 2 * coeff ((u : A) * D.uniformizer ^ p) ↔
      pR ^ ((T - p + 1) / 2) ∣ x := by
  have he : x ^ 2 * coeff ((u : A) * D.uniformizer ^ p) =
      pR ^ p * (coeff (u : A) * x ^ 2) := by
    simp only [map_mul, map_pow]
    ring
  rw [he, L.normRange_power_shift D m hm q hq,
    L.norm_oneTerm_divisibility D m hm q hq]


include hm hq in
private theorem normRange_scalar_term (T : ℕ) (a : A) (x : Rₚ) :
    pR ^ T ∣ x ^ 2 * coeff a ↔
      pR ^ ((T - (min (normCoeffValue D a) (T : ℕ∞)).toNat + 1) / 2) ∣ x := by
  by_cases ha : a = 0
  · subst a
    simp [normCoeffValue, DVR.idealExponent_bot]
  · obtain ⟨p, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha D.uniformizer_irreducible
    rw [hu, normCoeff_bounded_unit D]
    have ht : T - min p T = T - p := by omega
    rw [ht]
    exact L.normRange_unit_power_term D m hm q hq T p u x

include hm hq in
private theorem normRange_pair_terms (T : ℕ) (a b : A) (x y : Rₚ)
    (ho : normCoeffValue D a < (T : ℕ∞) → normCoeffValue D b < (T : ℕ∞) →
      normCoeffValue D a ≤ normCoeffValue D b)
    (hp : normCoeffValue D a < (T : ℕ∞) → normCoeffValue D b < (T : ℕ∞) →
      (min (normCoeffValue D a) (T : ℕ∞)).toNat % 2 ≠
        (min (normCoeffValue D b) (T : ℕ∞)).toNat % 2) :
    pR ^ T ∣ x ^ 2 * coeff a + y ^ 2 * coeff b ↔
      pR ^ T ∣ x ^ 2 * coeff a ∧ pR ^ T ∣ y ^ 2 * coeff b := by
  by_cases ha : normCoeffValue D a < (T : ℕ∞)
  · by_cases hb : normCoeffValue D b < (T : ℕ∞)
    · have ha0 : a ≠ 0 := by
        intro hz
        simpa [hz, normCoeffValue] using ha
      have hb0 : b ≠ 0 := by
        intro hz
        simpa [hz, normCoeffValue] using hb
      obtain ⟨p, u, hu⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 D.uniformizer_irreducible
      obtain ⟨r, v, hv⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 D.uniformizer_irreducible
      have hpa : p < T := by
        have h := ha
        rw [hu, normCoeff_value_unit D] at h
        exact_mod_cast h
      have hrb : r < T := by
        have h := hb
        rw [hv, normCoeff_value_unit D] at h
        exact_mod_cast h
      have hpr : p ≤ r := by
        have h := ho ha hb
        rw [hu, hv, normCoeff_value_unit D, normCoeff_value_unit D] at h
        exact_mod_cast h
      have hpar : p % 2 ≠ r % 2 := by
        have h := hp ha hb
        rw [hu, hv, normCoeff_bounded_unit D, normCoeff_bounded_unit D,
          min_eq_left hpa.le, min_eq_left hrb.le] at h
        exact h
      let j : ℕ := (r - p) / 2
      have hj : r = p + 2 * j + 1 := by dsimp only [j]; omega
      have hpow : pR ^ r = pR ^ p * (pR ^ j) ^ 2 * pR := by
        rw [hj, pow_add, pow_add, pow_one, show 2 * j = j * 2 by omega, pow_mul]
      have hf : x ^ 2 * coeff a + y ^ 2 * coeff b =
          pR ^ p * (coeff (u : A) * x ^ 2 + pR * coeff (v : A) * (pR ^ j * y) ^ 2) := by
        rw [hu, hv]
        simp only [map_mul, map_pow]
        rw [hpow]
        ring
      have he : (T - p) / 2 - j = (T - r + 1) / 2 := by omega
      calc
        pR ^ T ∣ x ^ 2 * coeff a + y ^ 2 * coeff b ↔
            pR ^ (T - p) ∣ coeff (u : A) * x ^ 2 +
              pR * coeff (v : A) * (pR ^ j * y) ^ 2 := by
          rw [hf, L.normRange_power_shift D m hm q hq]
        _ ↔ pR ^ ((T - p + 1) / 2) ∣ x ∧ pR ^ ((T - r + 1) / 2) ∣ y := by
          rw [L.norm_twoTerm_divisibility D m hm q hq,
            L.normRange_power_shift D m hm q hq, he]
        _ ↔ pR ^ T ∣ x ^ 2 * coeff a ∧ pR ^ T ∣ y ^ 2 * coeff b := by
          rw [hu, hv, L.normRange_unit_power_term D m hm q hq,
            L.normRange_unit_power_term D m hm q hq]
    · have hdA : D.uniformizer ^ T ∣ b :=
        (normCoeff_value_ge D T b).mp (le_of_not_gt hb)
      have hdR : pR ^ T ∣ coeff b := by
        simpa only [map_pow] using map_dvd (algebraMap A Rₚ) hdA
      have hd : pR ^ T ∣ y ^ 2 * coeff b := dvd_mul_of_dvd_right hdR _
      constructor
      · intro h
        refine ⟨?_, hd⟩
        convert dvd_sub h hd using 1 <;> ring
      · exact fun h => dvd_add h.1 h.2
  · have hdA : D.uniformizer ^ T ∣ a :=
      (normCoeff_value_ge D T a).mp (le_of_not_gt ha)
    have hdR : pR ^ T ∣ coeff a := by
      simpa only [map_pow] using map_dvd (algebraMap A Rₚ) hdA
    have hd : pR ^ T ∣ x ^ 2 * coeff a := dvd_mul_of_dvd_right hdR _
    constructor
    · intro h
      refine ⟨hd, ?_⟩
      convert dvd_sub h hd using 1 <;> ring
    · exact fun h => dvd_add h.1 h.2

include hm hq in
private theorem normRange_diagonal_test (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (x : Fin n → Rₚ) :
    pR^(D.ramificationIndex+i) ∣ ∑ a, x a^2*coeff (L.Q (v a : Fin n → A)) ↔
      ∀ a, pR^(D.ramificationIndex+i) ∣ x a^2*coeff (L.Q (v a : Fin n → A)) := by
  classical
  let f : Fin n → Rₚ := fun a => x a^2*coeff (L.Q (v a : Fin n → A))
  let s : Finset (Fin n) := Finset.univ.filter (fun a => a.val < 2)
  let t : Finset (Fin n) := Finset.univ.filter (fun a => ¬a.val < 2)
  have htail : ∀ a ∈ t, pR^(D.ramificationIndex+i) ∣ f a := by
    intro a ha
    have ha2 : 2 ≤ a.val := by
      have := (Finset.mem_filter.mp ha).2
      omega
    have hA := map_dvd (algebraMap A Rₚ) (hv.tail a ha2)
    have hR : (2*pR^i) ∣ coeff (L.Q (v a : Fin n → A)) := by
      simpa only [map_mul, map_ofNat, map_pow] using hA
    exact dvd_mul_of_dvd_right ((L.normRange_threshold D m q i _).mp hR) _
  have ht : pR^(D.ramificationIndex+i) ∣ ∑ a ∈ t, f a := Finset.dvd_sum htail
  have hsplit : (∑ a ∈ s, f a)+(∑ a ∈ t, f a) = ∑ a, f a := by
    dsimp only [s, t]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val < 2 <;> simp [ha]
  have hcard : s.card ≤ 2 := by
    have hsub : s.image Fin.val ⊆ ({0, 1} : Finset ℕ) := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      have ha2 := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hi : Function.Injective (Fin.val : Fin n → ℕ) := fun a b h => Fin.ext h
    calc
      s.card = (s.image Fin.val).card := (Finset.card_image_of_injective s hi).symm
      _ ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  constructor
  · intro h
    have hs : pR^(D.ramificationIndex+i) ∣ ∑ a ∈ s, f a := by
      have h' : pR^(D.ramificationIndex+i) ∣ (∑ a ∈ s, f a)+(∑ a ∈ t, f a) := by
        rw [hsplit]
        exact h
      convert dvd_sub h' ht using 1 <;> ring
    have hhead : ∀ a ∈ s, pR^(D.ramificationIndex+i) ∣ f a := by
      rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with hz | ho | ht
      · have hz' : s = ∅ := Finset.card_eq_zero.mp hz
        simp [hz']
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ho
        simpa [ha] using hs
      · obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp ht
        have ha2 : a.val < 2 := by
          have ha : a ∈ s := by rw [hsab]; simp
          exact (Finset.mem_filter.mp ha).2
        have hb2 : b.val < 2 := by
          have hb : b ∈ s := by rw [hsab]; simp
          exact (Finset.mem_filter.mp hb).2
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hsum : pR^(D.ramificationIndex+i) ∣ f a+f b := by simpa [hsab, hab] using hs
        have hpair : pR^(D.ramificationIndex+i) ∣ f a ∧ pR^(D.ramificationIndex+i) ∣ f b := by
          rcases (show (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) by omega) with h | h
          · exact (L.normRange_pair_terms D m hm q hq (D.ramificationIndex+i) _ _ (x a) (x b)
              (hv.ordered a b h.1 h.2) (hv.parity a b h.1 h.2)).mp hsum
          · have hs' : pR^(D.ramificationIndex+i) ∣ f b+f a := by simpa [add_comm] using hsum
            exact ((L.normRange_pair_terms D m hm q hq (D.ramificationIndex+i) _ _ (x b) (x a)
              (hv.ordered b a h.2 h.1) (hv.parity b a h.2 h.1)).mp hs').symm
        intro c hc
        have hc' : c = a ∨ c = b := by simpa [hsab] using hc
        rcases hc' with rfl | rfl
        · exact hpair.1
        · exact hpair.2
    intro a
    by_cases ha : a.val < 2
    · exact hhead a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    · exact htail a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  · intro h
    exact Finset.dvd_sum (fun a _ => h a)

private def normRangeScale (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i)) (a : Fin n) : A :=
  if a.val < 2 then D.uniformizer ^ ((D.ramificationIndex+i-
    (min (normCoeffValue D (L.Q (v a : Fin n → A)))
      ((D.ramificationIndex+i : ℕ) : ℕ∞)).toNat+1)/2) else 1

include hm hq in
private theorem normRange_coordinates (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (x : Fin n → Rₚ) :
    pR^(D.ramificationIndex+i) ∣ ∑ a, x a^2*coeff (L.Q (v a : Fin n → A)) ↔
      ∀ a, coeff (L.normRangeScale D i v a) ∣ x a := by
  rw [L.normRange_diagonal_test D m hm q hq i v hv x]
  constructor
  · intro h a
    by_cases ha : a.val < 2
    · simpa only [normRangeScale, if_pos ha, map_pow] using
        (L.normRange_scalar_term D m hm q hq (D.ramificationIndex+i)
          (L.Q (v a : Fin n → A)) (x a)).mp (h a)
    · simp only [normRangeScale, if_neg ha, map_one, one_dvd]
  · intro h a
    by_cases ha : a.val < 2
    · exact (L.normRange_scalar_term D m hm q hq (D.ramificationIndex+i)
        (L.Q (v a : Fin n → A)) (x a)).mpr
          (by simpa only [normRangeScale, if_pos ha, map_pow] using h a)
    · have hA := map_dvd (algebraMap A Rₚ) (hv.tail a (by omega))
      have hR : (2*pR^i) ∣ coeff (L.Q (v a : Fin n → A)) := by
        simpa only [map_mul, map_ofNat, map_pow] using hA
      exact dvd_mul_of_dvd_right ((L.normRange_threshold D m q i _).mp hR) _

private theorem normRange_scaled_mem (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice D.uniformizer i))
    (hv : L.IsNormAdaptedBasis D i v) (a : Fin n) :
    L.normRangeScale D i v a • (v a : Fin n → A) ∈ L.normLattice D.uniformizer i := by
  rw [L.normLattice_eq_of_adapted D i v hv]
  exact Submodule.subset_span (Set.mem_range_self a)

/-- At the same generic prime, the norm lattice has exactly its
scalar tensor range. The adapted basis,domain and flatness are internal. -/
theorem specialPrime_normRange (i : ℕ) :
    let R := Rₚ
    letI : IsDomain R := L.specialPrime_domain D m q hq hm
    LinearMap.range (L.scalarSubmoduleMap (O := R) (L.normLattice D.uniformizer i)) =
      (L.specialLattice D m hm q hq).normLattice (algebraMap A R D.uniformizer) i := by
  classical
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : Module.FaithfullyFlat A Rₚ := (L.specialPrime_faithfullyFlat D m q).2
  let hinj := FaithfulSMul.algebraMap_injective A Rₚ
  let LR := L.receivingLattice (E := FractionRing Rₚ) hinj
  change LinearMap.range (L.scalarSubmoduleMap (O := Rₚ) (L.normLattice D.uniformizer i)) =
    LR.normLattice pR i
  apply le_antisymm (L.receivingLattice_norm_range_le hinj D.uniformizer i)
  intro x hx
  have hp : x ∈ LinearMap.range
      (L.scalarSubmoduleMap (O := Rₚ) (L.pairingLattice D.uniformizer i)) := by
    rw [L.specialPrime_pairingRange D m hm q hq i]
    exact hx.1
  obtain ⟨w, hw⟩ := hp
  obtain ⟨v, hv, _hord⟩ := L.exists_normAdaptedBasis D i
  let r : Fin n → Rₚ := fun a => (v.baseChange Rₚ).repr w a
  have hw' : (∑ a, r a ⊗ₜ[A] v a) = w := by
    simpa only [r, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] using (v.baseChange Rₚ).sum_repr w
  let z : Fin n → LR.pairingLattice pR i := fun a =>
    r a • ⟨fun j => coeff ((v a).val j),
      L.receivingLattice_pairing_map_mem hinj D.uniformizer i (v a)⟩
  have hz : (∑ a, (z a).val) = x := by
    rw [← hw, ← hw']
    ext j
    simp only [map_sum, Finset.sum_apply, scalarSubmoduleMap_tmul, z,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hQ (a : Fin n) : LR.Q (z a).val = r a^2*coeff (L.Q (v a : Fin n → A)) := by
    change LR.Q (r a • (fun j => coeff ((v a).val j))) = _
    rw [QuadraticMap.map_smul, L.receivingLattice_Q_map]
    simp only [smul_eq_mul, pow_two]
  have hdiag : pR^(D.ramificationIndex+i) ∣
      ∑ a, r a^2*coeff (L.Q (v a : Fin n → A)) := by
    apply (L.normRange_threshold D m q i _).mp
    have hd := LR.pairing_quadratic_sum_congruence pR i Finset.univ z
    rw [hz] at hd
    simp only [hQ] at hd
    convert dvd_sub hx.2 hd using 1 <;> ring
  have hr := (L.normRange_coordinates D m hm q hq i v hv r).mp hdiag
  choose y hy using hr
  let b : Fin n → L.normLattice D.uniformizer i := fun a =>
    ⟨L.normRangeScale D i v a • (v a : Fin n → A), L.normRange_scaled_mem D i v hv a⟩
  refine ⟨∑ a, y a ⊗ₜ[A] b a, ?_⟩
  rw [← hz]
  ext j
  simp only [map_sum, Finset.sum_apply, scalarSubmoduleMap_tmul]
  apply Finset.sum_congr rfl
  intro a _
  change coeff (L.normRangeScale D i v a * (v a).val j) * y a =
    r a * coeff ((v a).val j)
  rw [hy a, map_mul]
  ring

/-- The source tangent derivation preserves receiving B_i,using the
proved tensor-range comparison rather than a caller range law. -/
theorem specialTangentDerivation_receivingNorm_mem
    (ell : AffineEtaleReduction.identityDifferential (A := A)
      (L.geometricDilatationStage D m).carrier →ₗ[A] A) (i : ℕ) (x : Fin n → Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    x ∈ (L.specialLattice D m hm q hq).normLattice pR i →
      (fun j => L.specialTangentDerivation D m q ell (x j)) ∈
        (L.specialLattice D m hm q hq).normLattice pR i := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  intro hx
  rw [← L.specialPrime_normRange D m hm q hq i] at hx ⊢
  exact L.specialTangentDerivation_normTensor_mem D m q ell i x hx
end ActualPrime
end LocalDensityMass.BasedLattice
