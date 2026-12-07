import LocalDensityMass.Invariants.NormIndexGap
import LocalDensityMass.Foundations.LatticeTheory.FundamentalGap
import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Invariants.QuadraticDefect
import LocalDensityMass.Foundations.LocalFields.SignedValuation
import LocalDensityMass.Foundations.GroupSchemes.SquareApproximation
import Mathlib.Order.SuccPred.Archimedean

/-! The upper weight bounds and the odd norm-index gap minimum. The bounds
use the normalized defect and the canonical generators. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "e" => D.ramificationIndex
local notation "ν" => L.canonicalNormExponent π hπ
local notation "ω" => L.canonicalWeightExponent π hπ
local notation "aₙ" => L.canonicalNormGenerator π hπ

private theorem map_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A F a ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective A F).ne ha

def canonicalGapDefect (r s : ℕ) : ℕ∞ :=
  QuadraticDefect.exponent π hπ (algebraMap A F (aₙ r) / algebraMap A F (aₙ s))

private theorem defect_inv (x : F) (hx : x ≠ 0) :
    QuadraticDefect.exponent (A := A) π hπ x =
      QuadraticDefect.exponent π hπ x⁻¹ := by
  have he : x * (x⁻¹) ^ 2 = x⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have h := QuadraticDefect.exponent_square_mul (A := A) π hπ x x⁻¹ (inv_ne_zero hx)
  rw [he] at h
  exact h.symm

theorem canonicalGapDefect_symm (r s : ℕ) :
    L.canonicalGapDefect D r s = L.canonicalGapDefect D s r := by
  have hr := map_ne_zero (F := F) (L.canonicalNormGenerator_ne_zero π hπ r)
  have hs := map_ne_zero (F := F) (L.canonicalNormGenerator_ne_zero π hπ s)
  have he : algebraMap A F (aₙ s) / algebraMap A F (aₙ r) =
      (algebraMap A F (aₙ r) / algebraMap A F (aₙ s))⁻¹ := by
    field_simp [hr, hs]
  unfold canonicalGapDefect
  rw [he]
  exact defect_inv D _ (div_ne_zero hr hs)

theorem weightExponent_le_normGroup_defect (S : Submodule A (Fin n → A))
    {a b : A} (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0)
    (hb : b ∈ L.normGroup S) (hb0 : b ≠ 0) :
    L.weightExponent S π hπ ≤ IsDiscreteValuationRing.addVal A b +
      QuadraticDefect.exponent π hπ (algebraMap A F b / algebraMap A F a) := by
  let x : F := algebraMap A F b / algebraMap A F a
  let C := QuadraticDefect.normalizedIdeal (A := A) x
  have haF := map_ne_zero (F := F) ha0
  have hbF := map_ne_zero (F := F) hb0
  have hx : x ≠ 0 := div_ne_zero hbF haF
  obtain ⟨t, w, hw, he⟩ := (L.normGroupDecomposition_of_generator S D ha b).mp hb
  have herror : x - (algebraMap A F t) ^ 2 = algebraMap A F w / algebraMap A F a := by
    dsimp [x]
    rw [he, map_add, map_mul, map_pow]
    field_simp [haF] <;> ring
  have hbc (c : A) (hc : c ∈ C) : b * c ∈ L.weightIdeal S π := by
    have hmem := (QuadraticDefect.normalizedIdeal_mem_iff x c hx).mp hc
      (algebraMap A F t)
    obtain ⟨u, hu⟩ := (FractionalIdeal.mem_spanSingleton A⁰).mp hmem
    simp only [Algebra.smul_def] at hu
    have hcu : b * c = u * w := by
      apply IsFractionRing.injective A F
      simp only [map_mul]
      calc
        algebraMap A F b * algebraMap A F c =
            algebraMap A F a * (x * algebraMap A F c) := by
          dsimp [x]
          field_simp [haF] <;> ring
        _ = algebraMap A F a * (algebraMap A F u * (x - (algebraMap A F t) ^ 2)) :=
          congrArg (fun z : F => algebraMap A F a * z) hu.symm
        _ = algebraMap A F u * algebraMap A F w := by
          rw [herror]
          field_simp [haF] <;> ring
    rw [hcu]
    exact (L.weightIdeal S π).mul_mem_left u hw
  have hC : Ideal.span {b} * C ≤ L.weightIdeal S π := by
    apply Ideal.mul_le.mpr
    intro z hz c hc
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hz
    simpa only [mul_assoc, mul_left_comm] using
      (L.weightIdeal S π).mul_mem_left u (hbc c hc)
  have hv := (DVR.idealExponent_le_iff π hπ (L.weightIdeal S π) (Ideal.span {b} * C)).mpr hC
  rw [DVR.idealExponent_mul, DVR.idealExponent_span_eq_addVal] at hv
  exact hv

private theorem scalar_pairing_le {r i : ℕ} (hri : r ≤ i) :
    L.scalarLattice (L.pairingLattice π r) (π ^ (i - r)) ≤ L.pairingLattice π i := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (L.mem_scalarLattice _ _ _).mp hx
  intro z
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨c, hc⟩ := hy z
  refine ⟨c, ?_⟩
  rw [hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hri]

theorem canonicalWeightExponent_gap_le_left {r i : ℕ} (hri : r ≤ i) :
    ω i ≤ ω r + 2 * (i - r) := by
  have hW := L.weightIdeal_mono (L.scalar_pairing_le D hri) π
  have h := (DVR.idealExponent_le_iff π hπ
    (L.weightIdeal (L.pairingLattice π i) π)
    (L.weightIdeal (L.scalarLattice (L.pairingLattice π r) (π ^ (i - r))) π)).mpr hW
  change L.weightExponent (L.pairingLattice π i) π hπ ≤
    L.weightExponent (L.scalarLattice (L.pairingLattice π r) (π ^ (i - r))) π hπ at h
  rw [L.weightExponent_scalarLattice D, ← L.canonicalWeightExponent_spec π hπ i,
    ← L.canonicalWeightExponent_spec π hπ r] at h
  have hn : ω i ≤ 2 * (i - r) + ω r := by exact_mod_cast h
  omega

theorem canonicalWeightExponent_gap_le_right {i s : ℕ} (his : i ≤ s) : ω i ≤ ω s := by
  exact (monotone_nat_of_le_succ (L.canonicalWeightExponent_mono D)) his

private theorem factor_of_addVal {a : A} (ha : a ≠ 0) (k : ℕ)
    (hk : IsDiscreteValuationRing.addVal A a = (k : ℕ∞)) :
    ∃ u : Aˣ, a = (u : A) * π ^ k := by
  obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hjk : j = k := ENat.coe_inj.mp
    ((IsDiscreteValuationRing.addVal_def a u hπ j hj).symm.trans hk)
  exact ⟨u, by simpa only [hjk] using hj⟩

private theorem canonical_generator_of_value {i : ℕ} {a : A}
    (ha : a ∈ L.normGroup (L.pairingLattice π i)) (ha0 : a ≠ 0)
    (hv : IsDiscreteValuationRing.addVal A a = (ν i : ℕ∞)) :
    L.IsNormGenerator (L.pairingLattice π i) a := by
  refine ⟨ha, ?_⟩
  obtain ⟨u, hu⟩ := factor_of_addVal D ha0 (ν i) hv
  rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, L.canonicalNormIdeal_eq]

theorem canonicalWeightExponent_gap_le_defect {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s) :
    (ω i : ℕ∞) ≤ ((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) +
      L.canonicalGapDefect D r s := by
  let x : A := π ^ (2 * (i - r)) * aₙ r
  let y : A := aₙ s
  let z : F := (algebraMap A F π) ^ (i - r)
  have hr0 := L.canonicalNormGenerator_ne_zero π hπ r
  have hy0 : y ≠ 0 := L.canonicalNormGenerator_ne_zero π hπ s
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero _ D.uniformizer_irreducible.ne_zero) hr0
  have hrF := map_ne_zero (F := F) hr0
  have hyF := map_ne_zero (F := F) hy0
  have hz0 : z ≠ 0 := pow_ne_zero _ (map_ne_zero (F := F) D.uniformizer_irreducible.ne_zero)
  have hxmem : x ∈ L.normGroup (L.pairingLattice π i) := by
    apply L.normGroup_mono (L.scalar_pairing_le D hri)
    apply (L.mem_normGroup_scalarLattice _ _ _).mpr
    refine ⟨aₙ r, (L.canonicalNormGenerator_spec π hπ r).1, ?_⟩
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm (i - r) 2]
  have hymem : y ∈ L.normGroup (L.pairingLattice π i) :=
    L.normGroup_mono (L.pairingLattice_antitone π his)
      (L.canonicalNormGenerator_spec π hπ s).1
  obtain ⟨u, hu⟩ := factor_of_addVal D hr0 (ν r)
    (L.canonicalNormGenerator_valuation π hπ r)
  have hxform : x = (u : A) * π ^ (ν r + 2 * (i - r)) := by
    dsimp [x]
    rw [hu, pow_add]
    ring
  have hxval := IsDiscreteValuationRing.addVal_def x u hπ _ hxform
  have hyval : IsDiscreteValuationRing.addVal A y = (ν s : ℕ∞) :=
    L.canonicalNormGenerator_valuation π hπ s
  have hxF : algebraMap A F x = z ^ 2 * algebraMap A F (aₙ r) := by
    dsimp [x, z]
    rw [map_mul, map_pow, ← pow_mul, Nat.mul_comm (i - r) 2]
  have hxy : algebraMap A F x / algebraMap A F y =
      (algebraMap A F (aₙ r) / algebraMap A F (aₙ s)) * z ^ 2 := by
    rw [hxF]
    dsimp [y]
    field_simp [hyF] <;> ring
  have hyx : algebraMap A F y / algebraMap A F x =
      (algebraMap A F (aₙ s) / algebraMap A F (aₙ r)) * (z⁻¹) ^ 2 := by
    rw [hxF]
    dsimp [y]
    field_simp [hrF, hz0] <;> ring
  have hgap := L.canonicalNormExponent_gap D hrs hri his
  by_cases hv : ν r + 2 * (i - r) ≤ ν s
  · have hni : ν i = ν r + 2 * (i - r) := by simpa only [min_eq_left hv] using hgap
    have ha := L.canonical_generator_of_value D hxmem hx0 (by rw [hxval, hni])
    have h := L.weightExponent_le_normGroup_defect D _ ha hx0 hymem hy0
    rw [← L.canonicalWeightExponent_spec π hπ i, hyval, hyx,
      QuadraticDefect.exponent_square_mul π hπ _ _ (inv_ne_zero hz0)] at h
    change (ω i : ℕ∞) ≤ (ν s : ℕ∞) + L.canonicalGapDefect D s r at h
    rw [← L.canonicalGapDefect_symm D r s] at h
    simpa only [max_eq_right hv] using h
  · have hv' : ν s ≤ ν r + 2 * (i - r) := by omega
    have hni : ν i = ν s := by simpa only [min_eq_right hv'] using hgap
    have ha := L.canonical_generator_of_value D hymem hy0 (by rw [hyval, hni])
    have h := L.weightExponent_le_normGroup_defect D _ ha hy0 hxmem hx0
    rw [← L.canonicalWeightExponent_spec π hπ i, hxval, hxy,
      QuadraticDefect.exponent_square_mul π hπ _ _ hz0] at h
    change (ω i : ℕ∞) ≤ ((ν r + 2 * (i - r) : ℕ) : ℕ∞) +
      L.canonicalGapDefect D r s at h
    simpa only [max_eq_left hv'] using h

private theorem value_integral (a : A) (k : ℕ)
    (hk : IsDiscreteValuationRing.addVal A a = (k : ℕ∞)) :
    DVR.value π hπ (algebraMap A F a) = ((k : ℤ) : WithTop ℤ) := by
  rw [DVR.value_algebraMap, hk]
  rfl

private theorem value_ratio {a b : A} (hb : b ≠ 0) (k l : ℕ)
    (haVal : IsDiscreteValuationRing.addVal A a = (k : ℕ∞))
    (hbVal : IsDiscreteValuationRing.addVal A b = (l : ℕ∞)) :
    DVR.value π hπ (algebraMap A F a / algebraMap A F b) =
      (((k : ℤ) - (l : ℤ) : ℤ) : WithTop ℤ) := by
  have hbF := map_ne_zero (F := F) hb
  have hvb := value_integral (F := F) D b l hbVal
  rw [DVR.value, if_neg hbF] at hvb
  have hlog : -WithZero.log (DVR.multiplicativeValuation π hπ (algebraMap A F b)) =
      (l : ℤ) := WithTop.coe_inj.mp hvb
  rw [div_eq_mul_inv, DVR.value_mul, DVR.value_inv π hπ _ hbF,
    value_integral D a k haVal]
  norm_cast
  rw [Int.subNatNat_eq_coe]
  omega

theorem fundamentalGapValue_of_odd {r s : ℕ} (hodd : (ν r + ν s) % 2 = 1) :
    L.fundamentalGapValue D r s =
      ((((ν r + ν s : ℕ) : ℤ) - 2 * (r : ℤ) : ℤ) : WithTop ℤ) := by
  rw [L.fundamentalGapValue_shift D r s, if_pos hodd, DVR.fractionalValue_principal,
    map_mul, DVR.value_mul,
    value_integral D _ _ (L.canonicalNormGenerator_valuation π hπ r),
    value_integral D _ _ (L.canonicalNormGenerator_valuation π hπ s)]
  norm_cast
  rw [Int.subNatNat_eq_coe]
  rw [show ∀ a : ℤ, Int.neg a = -a from fun _ => rfl]
  ring

theorem canonicalNormExponent_add_ge_two_mul (r s : ℕ) (hrs : r ≤ s) :
    2 * r ≤ ν r + ν s := by
  have hr := L.canonicalNormExponent_lower_bound π hπ r
  have hs := L.canonicalNormExponent_lower_bound π hπ s
  omega

private theorem defect_zero_of_odd_value (x : F) (k : ℤ)
    (hv : DVR.value π hπ x = (k : WithTop ℤ)) (hodd : k % 2 = 1) :
    QuadraticDefect.exponent (A := A) π hπ x = 0 := by
  have hx : x ≠ 0 := by
    intro he
    rw [he, DVR.value_zero] at hv
    exact WithTop.top_ne_coe hv
  have hI : QuadraticDefect.normalizedIdeal (A := A) x = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    apply (QuadraticDefect.normalizedIdeal_mem_iff x 1 hx).mpr
    intro z
    simp only [map_one, mul_one]
    by_cases hz : z = 0
    · simpa only [hz, zero_pow (by decide : 2 ≠ 0), sub_zero] using
        FractionalIdeal.mem_spanSingleton_self A⁰ x
    have hzv : DVR.value π hπ z ≠ ⊤ := (DVR.value_eq_top_iff π hπ z).not.mpr hz
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hzv
    have hz2 : DVR.value π hπ (z ^ 2) = ((j + j : ℤ) : WithTop ℤ) := by
      simpa only [pow_two, DVR.value_mul, ← hj, WithTop.coe_add]
    let v := DVR.additiveValuation (F := F) π hπ
    have hne : v x ≠ v (z ^ 2) := by
      change DVR.value π hπ x ≠ DVR.value π hπ (z ^ 2)
      rw [hv, hz2]
      intro he
      have hk := WithTop.coe_inj.mp he
      omega
    have hle : v (x - z ^ 2) ≤ v x := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [v.map_sub_eq_of_lt_left h]
      · rw [v.map_sub_eq_of_lt_right h]
        exact h.le
    have hincl : FractionalIdeal.spanSingleton A⁰ x ≤
        FractionalIdeal.spanSingleton A⁰ (x - z ^ 2) :=
      (DVR.value_le_iff_principal π hπ _ _).mp hle
    exact hincl (FractionalIdeal.mem_spanSingleton_self A⁰ x)
  rw [QuadraticDefect.exponent, hI, DVR.idealExponent_top]

theorem canonicalGapDefect_of_odd {r s : ℕ} (hodd : (ν r + ν s) % 2 = 1) :
    L.canonicalGapDefect D r s = 0 := by
  apply defect_zero_of_odd_value D _ ((ν r : ℤ) - (ν s : ℤ))
  · exact value_ratio D (L.canonicalNormGenerator_ne_zero π hπ s) _ _
      (L.canonicalNormGenerator_valuation π hπ r)
      (L.canonicalNormGenerator_valuation π hπ s)
  · omega

private theorem index_of_weight_le_succ (i : ℕ) (hw : ω i ≤ ν i + 1) :
    (L.normCongruenceIndex D i).toNat = e + i - ν i := by
  rw [L.normCongruenceIndex_gap_formula D i]
  have hνω := L.canonicalNormExponent_le_weightExponent π hπ i
  rcases L.canonicalWeight_parity_or_above D i with hp | hp <;> omega

theorem normCongruenceIndex_odd_junction {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hodd : (ν r + ν s) % 2 = 1) :
    (L.normCongruenceIndex D (r + (ν s - ν r - 1) / 2)).toNat =
        e + r - (ν r + ν s) / 2 ∧
      (L.normCongruenceIndex D (r + (ν s - ν r - 1) / 2 + 1)).toNat =
        e + r - (ν r + ν s) / 2 := by
  let j := r + (ν s - ν r - 1) / 2
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hrs' := hrs.2.2.1
  have hrj : r ≤ j := by dsimp [j]; omega
  have hjs : j + 1 ≤ s := by dsimp [j]; omega
  have h0 := L.canonicalNormExponent_gap D hrs hrj (show j ≤ s by omega)
  have h1 := L.canonicalNormExponent_gap D hrs (show r ≤ j + 1 by omega) hjs
  have hw0 := L.canonicalWeightExponent_gap_le_defect D hrs hrj (show j ≤ s by omega)
  have hw1 := L.canonicalWeightExponent_gap_le_defect D hrs (show r ≤ j + 1 by omega) hjs
  rw [L.canonicalGapDefect_of_odd D hodd, add_zero] at hw0 hw1
  have hw0' : ω j ≤ max (ν r + 2 * (j - r)) (ν s) := by exact_mod_cast hw0
  have hw1' : ω (j + 1) ≤ max (ν r + 2 * (j + 1 - r)) (ν s) := by exact_mod_cast hw1
  have hj : j = r + (ν s - ν r - 1) / 2 := rfl
  have hh0 : ω j ≤ ν j + 1 := by omega
  have hh1 : ω (j + 1) ≤ ν (j + 1) + 1 := by omega
  have hl0 := L.index_of_weight_le_succ D j hh0
  have hl1 := L.index_of_weight_le_succ D (j + 1) hh1
  change (L.normCongruenceIndex D j).toNat = _ ∧
    (L.normCongruenceIndex D (j + 1)).toNat = _
  constructor <;> omega

theorem normCongruenceIndex_gap_minimum_odd {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hodd : (ν r + ν s) % 2 = 1) :
    ∀ i, r ≤ i → i ≤ s →
      (L.normCongruenceIndex D (r + (ν s - ν r - 1) / 2)).toNat ≤
        (L.normCongruenceIndex D i).toNat := by
  let j := r + (ν s - ν r - 1) / 2
  let f := fun i => (L.normCongruenceIndex D i).toNat
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hrs' := hrs.2.2.1
  have hj : j = r + (ν s - ν r - 1) / 2 := rfl
  have hlow : r + (ν s - ν r) / 2 = j := by omega
  have hhigh : r + (ν s - ν r + 1) / 2 = j + 1 := by omega
  have hdown : AntitoneOn f (Set.Icc r j) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro k _ hk hk'
    change f (k + 1) ≤ f k
    apply L.normCongruenceIndex_antitone_gap D hrs hk.1
    have hk1 : k + 1 ≤ j := hk'.2
    omega
  have hup : MonotoneOn f (Set.Icc (j + 1) s) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro k _ hk hk'
    change f k ≤ f (k + 1)
    apply L.normCongruenceIndex_monotone_gap D hrs
    · have hk0 : j + 1 ≤ k := hk.1
      omega
    · exact hk'.2
  obtain ⟨h0, h1⟩ := L.normCongruenceIndex_odd_junction D hrs hodd
  have heq : f j = f (j + 1) := h0.trans h1.symm
  intro i hri his
  change f j ≤ f i
  by_cases hij : i ≤ j
  · exact hdown ⟨hri, hij⟩ ⟨by omega, le_rfl⟩ hij
  · have hji : j + 1 ≤ i := by omega
    rw [heq]
    exact hup ⟨le_rfl, by omega⟩ ⟨hji, his⟩ hji

theorem normCongruenceIndex_gap_minimum_odd_eq {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hodd : (ν r + ν s) % 2 = 1) :
    (L.normCongruenceIndex D (r + (ν s - ν r - 1) / 2)).toNat =
      e - (ν r + ν s - 2 * r) / 2 := by
  have h := (L.normCongruenceIndex_odd_junction D hrs hodd).1
  have hb := L.canonicalNormExponent_add_ge_two_mul D r s hrs.2.2.1.le
  omega

end LocalDensityMass.BasedLattice
