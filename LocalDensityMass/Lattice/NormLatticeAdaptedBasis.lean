import LocalDensityMass.Foundations.LocalFields.IdealValuation
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.LinearCombination

/-! The author's A-only norm-lattice criterion, conditional on an adapted basis.
The valuation is the exponent of the same principal norm ideal, including infinity
at zero. Existence and identification with canonical nu/omega are separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex

/-- Diagonal congruence for the Q, whose polar is 2h. -/
theorem normBasisCongruence (i : ℕ) {m : ℕ}
    (v : Fin m → (Fin n → A))
    (hv : ∀ a, v a ∈ L.pairingLattice π i) (x : Fin m → A) :
    2 * π^i ∣ L.Q (∑ a, x a • v a) - ∑ a, x a^2 * L.Q (v a) := by
  classical
  suffices hs : ∀ s : Finset (Fin m),
      2 * π^i ∣ L.Q (∑ a ∈ s, x a • v a) - ∑ a ∈ s, x a^2 * L.Q (v a) by
    exact hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp : 2 * π^i ∣ 2 * L.h (x a • v a) (∑ b ∈ s, x b • v b) := by
      apply mul_dvd_mul_left 2
      exact (L.pairingLattice π i).smul_mem (x a) (hv a) _
    have hq := L.Q_polar (x a • v a) (∑ b ∈ s, x b • v b)
    dsimp only [QuadraticMap.polar] at hq
    have hd : L.Q (x a • v a) = x a^2 * L.Q (v a) := by
      simp only [QuadraticMap.map_smul, smul_eq_mul, pow_two]
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    convert dvd_add ih hp using 1 <;> linear_combination hq + hd

private theorem unit_left_dvd (u : Aˣ) (a z : A) :
    a ∣ (u : A) * z ↔ a ∣ z := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(↑(u⁻¹) : A) * w, ?_⟩
    calc
      z = (↑(u⁻¹) : A) * ((u : A) * z) := by simp
      _ = a * ((↑(u⁻¹) : A) * w) := by rw [hw]; ring
  · exact fun hz => dvd_mul_of_dvd_right hz _

private theorem pi_dvd_square (x : A) : π ∣ x^2 ↔ π ∣ x := by
  constructor
  · intro hx
    have hs : D.reduction x ^ 2 = 0 := by
      rw [← map_pow]
      have hm : x^2 ∈ RingHom.ker D.reduction := by
        rw [D.reduction_kernel]
        exact Ideal.mem_span_singleton.mpr hx
      exact hm
    have hz : D.reduction x = 0 := eq_zero_of_pow_eq_zero hs
    have hm : x ∈ RingHom.ker D.reduction := hz
    rw [D.reduction_kernel] at hm
    exact Ideal.mem_span_singleton.mp hm
  · rintro ⟨z, rfl⟩
    exact ⟨π * z^2, by ring⟩

/-- The elementary two-term criterion over A, with all powers including zero. -/
theorem twoTerm_divisibility (k : ℕ) (u v : Aˣ) (x y : A) :
    π^k ∣ (u : A)*x^2 + π*(v : A)*y^2 ↔
      π^((k+1)/2) ∣ x ∧ π^(k/2) ∣ y := by
  induction k generalizing u v x y with
  | zero => simp
  | succ k ih =>
    have he : (k+1+1)/2 = k/2+1 := by omega
    constructor
    · intro h
      have hsum : π ∣ (u : A)*x^2 + π*(v : A)*y^2 :=
        dvd_trans (by exact ⟨π^k, by rw [pow_succ]; ring⟩) h
      have htail : π ∣ π*(v : A)*y^2 := ⟨(v : A)*y^2, by ring⟩
      have hux : π ∣ (u : A)*x^2 := by
        convert dvd_sub hsum htail using 1 <;> ring
      obtain ⟨x1, hx⟩ := (pi_dvd_square D x).mp ((unit_left_dvd u π (x^2)).mp hux)
      have hc : π^k ∣ (v : A)*y^2 + π*(u : A)*x1^2 := by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, mul_left_cancel₀ D.uniformizer_irreducible.ne_zero ?_⟩
        calc
          π*((v : A)*y^2 + π*(u : A)*x1^2) =
              (u : A)*x^2 + π*(v : A)*y^2 := by rw [hx]; ring
          _ = π^(k+1)*w := hw
          _ = π*(π^k*w) := by rw [pow_succ]; ring
      obtain ⟨hy, hx1⟩ := (ih v u y x1).mp hc
      obtain ⟨z, hz⟩ := hx1
      refine ⟨⟨z, ?_⟩, hy⟩
      rw [hx, hz, he, pow_succ]
      ring
    · rintro ⟨hx, hy⟩
      obtain ⟨z, hz⟩ := hx
      let x1 : A := π^(k/2)*z
      have hx : x = π*x1 := by rw [hz, he, pow_succ]; dsimp only [x1]; ring
      have hc := (ih v u y x1).mpr ⟨hy, ⟨z, rfl⟩⟩
      obtain ⟨w, hw⟩ := hc
      refine ⟨w, ?_⟩
      calc
        (u : A)*x^2 + π*(v : A)*y^2 =
            π*((v : A)*y^2 + π*(u : A)*x1^2) := by rw [hx]; ring
        _ = π*(π^k*w) := by rw [hw]
        _ = π^(k+1)*w := by rw [pow_succ]; ring

/-- The one-term criterion also covers an absent second coordinate. -/
theorem oneTerm_divisibility (k : ℕ) (u : Aˣ) (x : A) :
    π^k ∣ (u : A)*x^2 ↔ π^((k+1)/2) ∣ x := by
  simpa using twoTerm_divisibility D k u 1 x 0

/-- Exactly the low-coordinate conditions used by the norm-lattice test.
The parity values are clipped BEFORE conversion to Nat. -/
structure IsNormAdaptedBasis (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i)) : Prop where
  tail : ∀ a, 2 ≤ a.val → 2*π^i ∣ L.Q (v a : Fin n → A)
  ordered : ∀ a b, a.val = 0 → b.val = 1 →
    (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) < ((e+i : ℕ) : ℕ∞) →
    (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) < ((e+i : ℕ) : ℕ∞) →
    (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) ≤ (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A)))
  parity : ∀ a b, a.val = 0 → b.val = 1 →
    (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) < ((e+i : ℕ) : ℕ∞) →
    (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) < ((e+i : ℕ) : ℕ∞) →
    (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat % 2 ≠
      (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat % 2
  second : ∀ b, b.val = 1 →
    ((e+i : ℕ) : ℕ∞) ≤ (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v b : Fin n → A))} : Set A))) →
    2*π^i ∣ L.Q (v b : Fin n → A)

private theorem threshold_dvd (i : ℕ) (z : A) :
    2*π^i ∣ z ↔ π^(e+i) ∣ z := by
  rw [D.two_eq, mul_assoc, ← pow_add]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(D.twoUnit : A)*w, by rw [hw]; ring⟩
  · rintro ⟨w, hw⟩
    refine ⟨(↑(D.twoUnit⁻¹) : A)*w, ?_⟩
    rw [hw]
    calc
      π^(e+i)*w = ((D.twoUnit : A)*(↑(D.twoUnit⁻¹) : A))*(π^(e+i)*w) := by simp
      _ = ((D.twoUnit : A)*π^(e+i))*((↑(D.twoUnit⁻¹) : A)*w) := by ring

private theorem power_shift (T p : ℕ) (z : A) :
    π^T ∣ π^p*z ↔ π^(T-p) ∣ z := by
  by_cases hp : p ≤ T
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero p D.uniformizer_irreducible.ne_zero)]
  · have ht : T ≤ p := by omega
    have hd : π^T ∣ π^p*z := dvd_mul_of_dvd_left (pow_dvd_pow π ht) z
    simp [Nat.sub_eq_zero_of_le ht, hd]

private theorem value_unit_power (u : Aˣ) (p : ℕ) : (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({((u : A)*π^p)} : Set A))) = (p : ℕ∞) := by
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, DVR.idealExponent_span_pow]

private theorem value_ge_iff (T : ℕ) (a : A) :
    (T : ℕ∞) ≤ (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) ↔ π^T ∣ a := by
  rw [← DVR.idealExponent_span_pow π D.uniformizer_irreducible T, DVR.idealExponent_le_iff]
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]

private theorem bounded_unit_power (T : ℕ) (u : Aˣ) (p : ℕ) :
    (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({((u : A)*π^p)} : Set A))) ((T : ℕ) : ℕ∞)).toNat = min p T := by
  rw [value_unit_power D u p]
  by_cases hp : p ≤ T
  · have hc : (p : ℕ∞) ≤ (T : ℕ∞) := by exact_mod_cast hp
    simp [min_eq_left hp, min_eq_left hc]
  · have ht : T ≤ p := by omega
    have hc : (T : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast ht
    simp [min_eq_right ht, min_eq_right hc]

private theorem unit_power_term (T p : ℕ) (u : Aˣ) (x : A) :
    π^T ∣ x^2*((u : A)*π^p) ↔ π^((T-p+1)/2) ∣ x := by
  have he : x^2*((u : A)*π^p) = π^p*((u : A)*x^2) := by ring
  rw [he, power_shift D, oneTerm_divisibility D]

private theorem scalar_term (T : ℕ) (a x : A) :
    π^T ∣ x^2*a ↔ π^((T-(min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) ((T : ℕ) : ℕ∞)).toNat+1)/2) ∣ x := by
  by_cases ha : a = 0
  · subst a
    simp [DVR.idealExponent_bot]
  · obtain ⟨p, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha D.uniformizer_irreducible
    rw [hu, bounded_unit_power D]
    have ht : T-min p T = T-p := by omega
    rw [ht]
    exact unit_power_term D T p u x

private theorem pair_terms (T : ℕ) (a b x y : A)
    (ho : (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) < (T : ℕ∞) → (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({b} : Set A))) < (T : ℕ∞) → (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) ≤ (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({b} : Set A))))
    (hp : (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) < (T : ℕ∞) → (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({b} : Set A))) < (T : ℕ∞) →
      (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) ((T : ℕ) : ℕ∞)).toNat % 2 ≠ (min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({b} : Set A))) ((T : ℕ) : ℕ∞)).toNat % 2) :
    π^T ∣ x^2*a+y^2*b ↔ π^T ∣ x^2*a ∧ π^T ∣ y^2*b := by
  by_cases ha : (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({a} : Set A))) < (T : ℕ∞)
  · by_cases hb : (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({b} : Set A))) < (T : ℕ∞)
    · have ha0 : a ≠ 0 := by
        intro hz
        simpa [hz] using ha
      have hb0 : b ≠ 0 := by
        intro hz
        simpa [hz] using hb
      obtain ⟨p, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 D.uniformizer_irreducible
      obtain ⟨q, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 D.uniformizer_irreducible
      have hpa : p < T := by
        have h := ha
        rw [hu, value_unit_power D] at h
        exact_mod_cast h
      have hqb : q < T := by
        have h := hb
        rw [hv, value_unit_power D] at h
        exact_mod_cast h
      have hpq : p ≤ q := by
        have h := ho ha hb
        rw [hu, hv, value_unit_power D, value_unit_power D] at h
        exact_mod_cast h
      have hpar : p % 2 ≠ q % 2 := by
        have h := hp ha hb
        rw [hu, hv, bounded_unit_power D, bounded_unit_power D,
          min_eq_left (Nat.le_of_lt hpa), min_eq_left (Nat.le_of_lt hqb)] at h
        exact h
      let j : ℕ := (q-p)/2
      have hj : q = p+2*j+1 := by dsimp only [j]; omega
      have hpow : π^q = π^p*(π^j)^2*π := by
        rw [hj, pow_add, pow_add, pow_one, show 2*j = j*2 by omega, pow_mul]
      have hf : x^2*a+y^2*b = π^p*((u : A)*x^2+π*(v : A)*(π^j*y)^2) := by
        rw [hu, hv, hpow]
        ring
      have he : (T-p)/2-j = (T-q+1)/2 := by omega
      calc
        π^T ∣ x^2*a+y^2*b ↔
            π^(T-p) ∣ (u : A)*x^2+π*(v : A)*(π^j*y)^2 := by
          rw [hf, power_shift D]
        _ ↔ π^((T-p+1)/2) ∣ x ∧ π^((T-q+1)/2) ∣ y := by
          rw [twoTerm_divisibility D, power_shift D, he]
        _ ↔ π^T ∣ x^2*a ∧ π^T ∣ y^2*b := by
          rw [hu, hv, unit_power_term D, unit_power_term D]
    · have hd : π^T ∣ y^2*b :=
        dvd_mul_of_dvd_right ((value_ge_iff D T b).mp (le_of_not_gt hb)) _
      constructor
      · intro h
        refine ⟨?_, hd⟩
        convert dvd_sub h hd using 1 <;> ring
      · exact fun h => dvd_add h.1 h.2
  · have hd : π^T ∣ x^2*a :=
      dvd_mul_of_dvd_right ((value_ge_iff D T a).mp (le_of_not_gt ha)) _
    constructor
    · intro h
      refine ⟨hd, ?_⟩
      convert dvd_sub h hd using 1 <;> ring
    · exact fun h => dvd_add h.1 h.2

private theorem diagonal_test (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v) (x : Fin n → A) :
    π^(e+i) ∣ ∑ a, x a^2*L.Q (v a : Fin n → A) ↔
      ∀ a, π^(e+i) ∣ x a^2*L.Q (v a : Fin n → A) := by
  classical
  let f : Fin n → A := fun a => x a^2*L.Q (v a : Fin n → A)
  let s : Finset (Fin n) := Finset.univ.filter (fun a => a.val < 2)
  let t : Finset (Fin n) := Finset.univ.filter (fun a => ¬a.val < 2)
  have htail : ∀ a ∈ t, π^(e+i) ∣ f a := by
    intro a ha
    have ha2 : 2 ≤ a.val := by
      have := (Finset.mem_filter.mp ha).2
      omega
    exact dvd_mul_of_dvd_right ((threshold_dvd D i _).mp (hv.tail a ha2)) _
  have ht : π^(e+i) ∣ ∑ a ∈ t, f a := Finset.dvd_sum htail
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
    have hs : π^(e+i) ∣ ∑ a ∈ s, f a := by
      have h' : π^(e+i) ∣ (∑ a ∈ s, f a)+(∑ a ∈ t, f a) := by
        rw [hsplit]
        exact h
      convert dvd_sub h' ht using 1 <;> ring
    have hhead : ∀ a ∈ s, π^(e+i) ∣ f a := by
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
        have hsum : π^(e+i) ∣ f a+f b := by simpa [hsab, hab] using hs
        have hpair : π^(e+i) ∣ f a ∧ π^(e+i) ∣ f b := by
          rcases (show (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) by omega) with h | h
          · exact (pair_terms D (e+i) _ _ (x a) (x b)
              (hv.ordered a b h.1 h.2) (hv.parity a b h.1 h.2)).mp hsum
          · have hs' : π^(e+i) ∣ f b+f a := by simpa [add_comm] using hsum
            exact ((pair_terms D (e+i) _ _ (x b) (x a)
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

/-- The B_i is spanned by the scaled members of the same adapted basis.
This is conditional: existence and nu/omega identification are not hypotheses
hidden in an alternative lattice or norm generator. -/
theorem normLattice_eq_of_adapted (i : ℕ)
    (v : Module.Basis (Fin n) A ↥(L.pairingLattice π i))
    (hv : L.IsNormAdaptedBasis D i v) :
    L.normLattice π i = Submodule.span A (Set.range (fun a : Fin n =>
      (if a.val < 2 then π^((e+i-(min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat+1)/2)
       else 1) • (v a : Fin n → A))) := by
  classical
  let c : Fin n → A := fun a =>
    if a.val < 2 then π^((e+i-(min (DVR.idealExponent D.uniformizer D.uniformizer_irreducible (Ideal.span ({(L.Q (v a : Fin n → A))} : Set A))) (((e+i) : ℕ) : ℕ∞)).toNat+1)/2) else 1
  let w : Fin n → (Fin n → A) := fun a => (v a : Fin n → A)
  have hcoord : ∀ (x : Fin n → A),
      π^(e+i) ∣ ∑ a, x a^2*L.Q (w a) ↔ ∀ a, c a ∣ x a := by
    intro x
    rw [diagonal_test L D i v hv x]
    constructor
    · intro h a
      by_cases ha : a.val < 2
      · simpa only [c, if_pos ha, w] using
          (scalar_term D (e+i) (L.Q (w a)) (x a)).mp (h a)
      · simp only [c, if_neg ha, one_dvd]
    · intro h a
      by_cases ha : a.val < 2
      · exact (scalar_term D (e+i) (L.Q (w a)) (x a)).mpr (by simpa only [c, if_pos ha, w] using h a)
      · exact dvd_mul_of_dvd_right ((threshold_dvd D i _).mp (hv.tail a (by omega))) _
  apply le_antisymm
  · intro z hz
    let zA : L.pairingLattice π i := ⟨z, hz.1⟩
    let x : Fin n → A := v.repr zA
    have hx : (∑ a, x a • w a) = z := by
      have h := congrArg (fun z : L.pairingLattice π i => (z : Fin n → A)) (v.sum_repr zA)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, x, w, zA] using h
    have hcong := L.normBasisCongruence D i w (fun a => (v a).property) x
    have hdiag : π^(e+i) ∣ ∑ a, x a^2*L.Q (w a) := by
      have hzQ : 2*π^i ∣ L.Q (∑ a, x a • w a) := by rw [hx]; exact hz.2
      apply (threshold_dvd D i _).mp
      convert dvd_sub hzQ hcong using 1 <;> ring
    have hxc := (hcoord x).mp hdiag
    choose y hy using hxc
    have hzsum : z = ∑ a, y a • (c a • w a) := by
      rw [← hx]
      apply Finset.sum_congr rfl
      intro a _
      rw [hy a, smul_smul, mul_comm]
    change z ∈ Submodule.span A (Set.range (fun a => c a • w a))
    rw [hzsum]
    apply Submodule.sum_mem
    intro a _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  · apply Submodule.span_le.mpr
    rintro z ⟨a, rfl⟩
    refine ⟨(L.pairingLattice π i).smul_mem (c a) (v a).property, ?_⟩
    apply (threshold_dvd D i _).mpr
    have hQ : L.Q (c a • w a) = (c a)^2*L.Q (w a) := by
      simp only [QuadraticMap.map_smul, smul_eq_mul, pow_two]
    change π^(e+i) ∣ L.Q (c a • w a)
    rw [hQ]
    by_cases ha : a.val < 2
    · apply (scalar_term D (e+i) (L.Q (w a)) (c a)).mpr
      simpa only [c, if_pos ha] using (dvd_refl (c a))
    · exact dvd_mul_of_dvd_right ((threshold_dvd D i _).mp (hv.tail a (by omega))) _

end LocalDensityMass.BasedLattice
