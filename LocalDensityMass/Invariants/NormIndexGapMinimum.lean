import LocalDensityMass.Invariants.NormIndexGapWeight
import LocalDensityMass.Invariants.NormIndexGapOdd
import LocalDensityMass.Invariants.NormIndexGap
import LocalDensityMass.Foundations.LatticeTheory.FundamentalGap
import LocalDensityMass.Foundations.LocalFields.SignedValuation
import LocalDensityMass.Invariants.QuadraticDefect
import Mathlib.Order.SuccPred.Archimedean

/-! The even fundamental value, the two gap minima and the resulting valley
identity. Natural subtraction is applied to the full sum. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.DVR
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]

theorem fractionalValue_sup (π : A) (hπ : Irreducible π) (I J : FractionalIdeal A⁰ F) :
    fractionalValue π hπ (I ⊔ J) = min (fractionalValue π hπ I) (fractionalValue π hπ J) := by
  rcases le_total (fractionalValue π hπ I) (fractionalValue π hπ J) with h | h
  · have hJI := (fractionalValue_le_iff π hπ I J).mp h
    rw [sup_eq_left.mpr hJI, min_eq_left h]
  · have hIJ := (fractionalValue_le_iff π hπ J I).mp h
    rw [sup_eq_right.mpr hIJ, min_eq_right h]

end LocalDensityMass.DVR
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
local notation "λᵢ" => fun i => ENat.toNat (L.normCongruenceIndex D i)

private theorem map_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A F a ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective A F).ne ha

theorem fractionalValue_defect (x : F) (hx : x ≠ 0) :
    DVR.fractionalValue π hπ (QuadraticDefect.ideal (A := A) x) =
      DVR.value π hπ x + DVR.signedExponent (QuadraticDefect.exponent π hπ x) := by
  simpa only [QuadraticDefect.ideal_recover x hx, DVR.fractionalValue_mul,
    DVR.fractionalValue_principal, DVR.fractionalValue_coe,
    QuadraticDefect.exponent, DVR.signedExponent]

private theorem fractionalValue_add (I J : FractionalIdeal A⁰ F) :
    DVR.fractionalValue π hπ (I + J) =
      min (DVR.fractionalValue π hπ I) (DVR.fractionalValue π hπ J) :=
  DVR.fractionalValue_sup π hπ I J

private theorem value_integral (a : A) (k : ℕ)
    (hk : IsDiscreteValuationRing.addVal A a = (k : ℕ∞)) :
    DVR.value π hπ (algebraMap A F a) = ((k : ℤ) : WithTop ℤ) := by
  rw [DVR.value_algebraMap, hk]
  rfl

private theorem norm_value (i : ℕ) :
    DVR.fractionalValue π hπ (L.fractionalNorm (L.pairingLattice π i)) =
      ((ν i : ℤ) : WithTop ℤ) := by
  rw [fractionalNorm, DVR.fractionalValue_coe]
  change WithTop.map (fun k : ℕ => (k : ℤ))
    (L.normExponent (L.pairingLattice π i) π hπ) = _
  rw [← L.canonicalNormExponent_spec π hπ i]
  rfl

private theorem weight_value (i : ℕ) :
    DVR.fractionalValue π hπ (L.fractionalWeight (L.pairingLattice π i) π) =
      ((ω i : ℤ) : WithTop ℤ) := by
  rw [fractionalWeight, DVR.fractionalValue_coe]
  change WithTop.map (fun k : ℕ => (k : ℤ))
    (L.weightExponent (L.pairingLattice π i) π hπ) = _
  rw [← L.canonicalWeightExponent_spec π hπ i]
  rfl

private theorem two_pow_value (k : ℕ) :
    DVR.value π hπ (algebraMap A F ((2 : A) * π ^ k)) =
      (((e + k : ℕ) : ℤ) : WithTop ℤ) := by
  have he : (2 : A) * π ^ k = (D.twoUnit : A) * π ^ (e + k) := by
    rw [D.two_eq, pow_add]
    ring
  exact value_integral D _ _ (IsDiscreteValuationRing.addVal_def _ D.twoUnit hπ _ he)

theorem fundamentalGapValue_of_even {r s : ℕ} (hev : (ν r + ν s) % 2 = 0) :
    L.fundamentalGapValue D r s = ((-(2 * (r : ℤ)) : ℤ) : WithTop ℤ) +
      min (min ((((ν r + ν s : ℕ) : ℤ) : WithTop ℤ) +
        DVR.signedExponent (L.canonicalGapDefect D r s))
        (((ν r + ω s : ℕ) : ℤ) : WithTop ℤ))
      (min (((ν s + ω r : ℕ) : ℤ) : WithTop ℤ)
        (((e + (ν r + ν s) / 2 + r : ℕ) : ℤ) : WithTop ℤ)) := by
  have hr := L.canonicalNormGenerator_ne_zero π hπ r
  have hs := L.canonicalNormGenerator_ne_zero π hπ s
  have hrF := map_ne_zero (F := F) hr
  have hsF := map_ne_zero (F := F) hs
  have hpF : algebraMap A F ((aₙ r) * (aₙ s)) ≠ 0 := map_ne_zero (mul_ne_zero hr hs)
  have he : algebraMap A F ((aₙ r) * (aₙ s)) =
      (algebraMap A F (aₙ r) / algebraMap A F (aₙ s)) *
        (algebraMap A F (aₙ s)) ^ 2 := by
    rw [map_mul]
    field_simp [hsF] <;> ring
  have hd : QuadraticDefect.exponent π hπ (algebraMap A F ((aₙ r) * (aₙ s))) =
      L.canonicalGapDefect D r s := by
    rw [he, QuadraticDefect.exponent_square_mul π hπ _ _ hsF]
    rfl
  have hv : DVR.value π hπ (algebraMap A F ((aₙ r) * (aₙ s))) =
      (((ν r + ν s : ℕ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, DVR.value_mul,
      value_integral D _ _ (L.canonicalNormGenerator_valuation π hπ r),
      value_integral D _ _ (L.canonicalNormGenerator_valuation π hπ s)]
    norm_cast
  have hdef := fractionalValue_defect D _ hpF
  rw [hv, hd] at hdef
  have hNW : DVR.fractionalValue π hπ
      (L.fractionalNorm (L.pairingLattice π r) *
        L.fractionalWeight (L.pairingLattice π s) π) =
      (((ν r + ω s : ℕ) : ℤ) : WithTop ℤ) := by
    rw [DVR.fractionalValue_mul, L.norm_value D r, L.weight_value D s]
    norm_cast
  have hWN : DVR.fractionalValue π hπ
      (L.fractionalNorm (L.pairingLattice π s) *
        L.fractionalWeight (L.pairingLattice π r) π) =
      (((ν s + ω r : ℕ) : ℤ) : WithTop ℤ) := by
    rw [DVR.fractionalValue_mul, L.norm_value D s, L.weight_value D r]
    norm_cast
  have hH : DVR.fractionalValue π hπ (L.fundamentalDyadicThreshold D r s) =
      (((e + (ν r + ν s) / 2 + r : ℕ) : ℤ) : WithTop ℤ) := by
    rw [fundamentalDyadicThreshold, DVR.fractionalValue_principal, two_pow_value]
    congr 1
    omega
  rw [L.fundamentalGapValue_shift D r s, if_neg (by omega), fundamentalEven,
    fundamentalThreshold]
  simp only [fractionalValue_add D, hdef, hNW, hWN, hH]
  congr 1
  ac_rfl

private theorem even_layout {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (hev : (ν r + ν s) % 2 = 0) :
    let j := r + (ν s - ν r) / 2
    r ≤ j ∧ j ≤ s ∧ ν j = ν s ∧ ν r + 2 * (j - r) = ν s ∧
      r + (ν s - ν r + 1) / 2 = j := by
  let j := r + (ν s - ν r) / 2
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hrs' := hrs.2.2.1
  have hrj : r ≤ j := by dsimp [j]; omega
  have hjs : j ≤ s := by dsimp [j]; omega
  have hg := L.canonicalNormExponent_gap D hrs hrj hjs
  have hj : j = r + (ν s - ν r) / 2 := rfl
  change r ≤ j ∧ j ≤ s ∧ ν j = ν s ∧ ν r + 2 * (j - r) = ν s ∧ _
  exact ⟨hrj, hjs, by omega, by omega, by omega⟩

private theorem even_cast_identity (r j nr ns wr ws w ee : ℕ) (δ : ℕ∞)
    (hrj : r ≤ j) (hr : r ≤ nr) (hw : j ≤ w)
    (hns : nr + 2 * (j - r) = ns)
    (hweight : (w : ℕ∞) = min (min ((wr + 2 * (j - r) : ℕ) : ℕ∞) (ws : ℕ∞))
      ((ns : ℕ∞) + δ)) :
    ((-(2 * (r : ℤ)) : ℤ) : WithTop ℤ) +
      min (min ((((nr + ns : ℕ) : ℤ) : WithTop ℤ) + DVR.signedExponent δ)
        (((nr + ws : ℕ) : ℤ) : WithTop ℤ))
      (min (((ns + wr : ℕ) : ℤ) : WithTop ℤ)
        (((ee + (nr + ns) / 2 + r : ℕ) : ℤ) : WithTop ℤ)) =
      (((nr + min w (ee + j) - 2 * r : ℕ) : ℤ) : WithTop ℤ) := by
  have hnonneg : 2 * r ≤ nr + min w (ee + j) := by omega
  have hsub : -(2 * (r : ℤ)) + ((nr + min w (ee + j) : ℕ) : ℤ) =
      ((nr + min w (ee + j) - 2 * r : ℕ) : ℤ) := by omega
  suffices hnum : min (min ((((nr + ns : ℕ) : ℤ) : WithTop ℤ) + DVR.signedExponent δ)
      (((nr + ws : ℕ) : ℤ) : WithTop ℤ))
      (min (((ns + wr : ℕ) : ℤ) : WithTop ℤ)
        (((ee + (nr + ns) / 2 + r : ℕ) : ℤ) : WithTop ℤ)) =
      (((nr + min w (ee + j) : ℕ) : ℤ) : WithTop ℤ) by
    rw [hnum]
    exact_mod_cast hsub
  have hmin (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) b := rfl
  by_cases hd : δ = ⊤
  · subst δ
    have hw' : w = min (wr + 2 * (j - r)) ws := by
      have hh : (w : ℕ∞) = min ((wr + 2 * (j - r) : ℕ) : ℕ∞) (ws : ℕ∞) := by
        simpa using hweight
      exact ENat.natCast_inj.mp (by simpa only [hmin] using hh)
    have hn : min (nr + ws) (min (ns + wr) (ee + (nr + ns) / 2 + r)) =
        nr + min w (ee + j) := by omega
    have hh : min (((nr + ws : ℕ) : ℤ) : WithTop ℤ)
        (min (((ns + wr : ℕ) : ℤ) : WithTop ℤ)
          (((ee + (nr + ns) / 2 + r : ℕ) : ℤ) : WithTop ℤ)) =
        (((nr + min w (ee + j) : ℕ) : ℤ) : WithTop ℤ) := by exact_mod_cast hn
    have ht : DVR.signedExponent (⊤ : ℕ∞) = ⊤ := rfl
    simpa only [ht, add_top, min_top_left] using hh
  · lift δ to ℕ using hd with d
    have hw' : w = min (min (wr + 2 * (j - r)) ws) (ns + d) := by
      exact ENat.natCast_inj.mp (by
        simpa only [hmin, ENat.natCast_add] using hweight)
    have hn : min (min (nr + ns + d) (nr + ws))
        (min (ns + wr) (ee + (nr + ns) / 2 + r)) = nr + min w (ee + j) := by omega
    change min (min ((((nr + ns : ℕ) : ℤ) : WithTop ℤ) + ((d : ℤ) : WithTop ℤ))
        (((nr + ws : ℕ) : ℤ) : WithTop ℤ))
      (min (((ns + wr : ℕ) : ℤ) : WithTop ℤ)
        (((ee + (nr + ns) / 2 + r : ℕ) : ℤ) : WithTop ℤ)) = _
    exact_mod_cast hn

theorem fundamentalGapValue_even_eq {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hev : (ν r + ν s) % 2 = 0) :
    L.fundamentalGapValue D r s =
      (((ν r + min (ω (r + (ν s - ν r) / 2)) (e + (r + (ν s - ν r) / 2)) -
        2 * r : ℕ) : ℤ) : WithTop ℤ) := by
  let j := r + (ν s - ν r) / 2
  obtain ⟨hrj, hjs, hνj, hns, hceil⟩ := L.even_layout D hrs hev
  have hw := L.canonicalWeightExponent_gap D hrs hrj hjs
  rw [hns, max_self] at hw
  have hr := L.canonicalNormExponent_lower_bound π hπ r
  have hjν := L.canonicalNormExponent_lower_bound π hπ j
  have hνω := L.canonicalNormExponent_le_weightExponent π hπ j
  rw [L.fundamentalGapValue_of_even D hev]
  exact even_cast_identity r j (ν r) (ν s) (ω r) (ω s) (ω j) e
    (L.canonicalGapDefect D r s) hrj hr (by omega) hns hw

private theorem even_valley {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (hev : (ν r + ν s) % 2 = 0) :
    let k := r + (ν s - ν r) / 2
    r ≤ k ∧ k ≤ s ∧ (∀ i, r ≤ i → i < k → λᵢ (i + 1) ≤ λᵢ i) ∧
      (∀ i, k ≤ i → i < s → λᵢ i ≤ λᵢ (i + 1)) := by
  let k := r + (ν s - ν r) / 2
  obtain ⟨hrk, hks, hνk, hns, hceil⟩ := L.even_layout D hrs hev
  change r ≤ k ∧ k ≤ s ∧ _
  refine ⟨hrk, hks, ?_, ?_⟩
  · intro i hri hik
    apply L.normCongruenceIndex_antitone_gap D hrs hri
    change i + 1 ≤ k
    omega
  · intro i hki his
    apply L.normCongruenceIndex_monotone_gap D hrs
    · rw [hceil]
      exact hki
    · omega

private theorem odd_valley {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (hodd : (ν r + ν s) % 2 = 1) :
    let k := r + (ν s - ν r - 1) / 2
    r ≤ k ∧ k ≤ s ∧ (∀ i, r ≤ i → i < k → λᵢ (i + 1) ≤ λᵢ i) ∧
      (∀ i, k ≤ i → i < s → λᵢ i ≤ λᵢ (i + 1)) := by
  let k := r + (ν s - ν r - 1) / 2
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hrs' := hrs.2.2.1
  have hk : k = r + (ν s - ν r - 1) / 2 := rfl
  have hrk : r ≤ k := by omega
  have hks : k + 1 ≤ s := by omega
  have hfloor : r + (ν s - ν r) / 2 = k := by omega
  have hceil : r + (ν s - ν r + 1) / 2 = k + 1 := by omega
  change r ≤ k ∧ k ≤ s ∧ _
  refine ⟨hrk, by omega, ?_, ?_⟩
  · intro i hri hik
    apply L.normCongruenceIndex_antitone_gap D hrs hri
    rw [hfloor]
    omega
  · intro i hki his
    by_cases hik : i = k
    · obtain ⟨h0, h1⟩ := L.normCongruenceIndex_odd_junction D hrs hodd
      have heq : λᵢ k = λᵢ (k + 1) := h0.trans h1.symm
      simpa only [hik] using heq.le
    · apply L.normCongruenceIndex_monotone_gap D hrs
      · rw [hceil]
        omega
      · omega

theorem normCongruenceIndex_gap_minimum_even {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hev : (ν r + ν s) % 2 = 0) :
    ∀ i, r ≤ i → i ≤ s → λᵢ (r + (ν s - ν r) / 2) ≤ λᵢ i := by
  let k := r + (ν s - ν r) / 2
  obtain ⟨hrk, hks, hdown, hup⟩ := L.even_valley D hrs hev
  have hanti : AntitoneOn λᵢ (Set.Icc r k) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro i _ hi hi'
    change λᵢ (i + 1) ≤ λᵢ i
    have hi1 : i + 1 ≤ k := hi'.2
    exact hdown i hi.1 (by omega)
  have hmono : MonotoneOn λᵢ (Set.Icc k s) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro i _ hi hi'
    change λᵢ i ≤ λᵢ (i + 1)
    have hi1 : i + 1 ≤ s := hi'.2
    exact hup i hi.1 (by omega)
  intro i hri his
  change λᵢ k ≤ λᵢ i
  by_cases hik : i ≤ k
  · exact hanti ⟨hri, hik⟩ ⟨hrk, le_rfl⟩ hik
  · exact hmono ⟨le_rfl, hks⟩ ⟨by omega, his⟩ (by omega)

theorem normCongruenceIndex_gap_minimum_even_eq {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hev : (ν r + ν s) % 2 = 0) :
    λᵢ (r + (ν s - ν r) / 2) =
      e - (ν r + min (ω (r + (ν s - ν r) / 2)) (e + (r + (ν s - ν r) / 2)) -
        2 * r) / 2 := by
  let k := r + (ν s - ν r) / 2
  obtain ⟨hrk, hks, hνk, hns, hceil⟩ := L.even_layout D hrs hev
  have hr := L.canonicalNormExponent_lower_bound π hπ r
  have hkν := L.canonicalNormExponent_lower_bound π hπ k
  have hνω := L.canonicalNormExponent_le_weightExponent π hπ k
  have hn : 2 * r ≤ ν r + min (ω k) (e + k) := by omega
  change (L.normCongruenceIndex D k).toNat =
    e - (ν r + min (ω k) (e + k) - 2 * r) / 2
  have hlin : ν k = ν r + 2 * (k - r) := hνk.trans hns.symm
  have hrk' : r ≤ k := hrk
  rw [L.normCongruenceIndex_gap_formula D k]
  by_cases hw : ω k ≤ e + k <;> omega

theorem n_gap_valley {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s) :
    ∃ k, r ≤ k ∧ k ≤ s ∧ (∀ i, r ≤ i → i < k → λᵢ (i + 1) ≤ λᵢ i) ∧
      (∀ i, k ≤ i → i < s → λᵢ i ≤ λᵢ (i + 1)) := by
  by_cases hev : (ν r + ν s) % 2 = 0
  · exact ⟨r + (ν s - ν r) / 2, L.even_valley D hrs hev⟩
  · have hodd : (ν r + ν s) % 2 = 1 := by omega
    exact ⟨r + (ν s - ν r - 1) / 2, L.odd_valley D hrs hodd⟩

/-- Between consecutive Jordan scales the norm-index lengths first weakly decrease
and then weakly increase. Their minimum is e − ⌊f/2⌋ for gap exponent f. -/
theorem norm_index_eq_weighted_gap_minimum {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s) :
    ∃ k f : ℕ, r ≤ k ∧ k ≤ s ∧
      (∀ i, r ≤ i → i < k → λᵢ (i + 1) ≤ λᵢ i) ∧
      (∀ i, k ≤ i → i < s → λᵢ i ≤ λᵢ (i + 1)) ∧
      L.fundamentalGapValue D r s = ((f : ℤ) : WithTop ℤ) ∧
      (∀ i, r ≤ i → i ≤ s → λᵢ k ≤ λᵢ i) ∧ λᵢ k = e - f / 2 := by
  by_cases hev : (ν r + ν s) % 2 = 0
  · let k := r + (ν s - ν r) / 2
    let f := ν r + min (ω k) (e + k) - 2 * r
    obtain ⟨hrk, hks, hdown, hup⟩ := L.even_valley D hrs hev
    refine ⟨k, f, hrk, hks, hdown, hup, ?_, ?_, ?_⟩
    · exact L.fundamentalGapValue_even_eq D hrs hev
    · exact L.normCongruenceIndex_gap_minimum_even D hrs hev
    · exact L.normCongruenceIndex_gap_minimum_even_eq D hrs hev
  · have hodd : (ν r + ν s) % 2 = 1 := by omega
    let k := r + (ν s - ν r - 1) / 2
    let f := ν r + ν s - 2 * r
    obtain ⟨hrk, hks, hdown, hup⟩ := L.odd_valley D hrs hodd
    refine ⟨k, f, hrk, hks, hdown, hup, ?_, ?_, ?_⟩
    · have h := L.fundamentalGapValue_of_odd D hodd
      have hb := L.canonicalNormExponent_add_ge_two_mul D r s hrs.2.2.1.le
      have he : ((ν r + ν s : ℕ) : ℤ) - 2 * (r : ℤ) =
          ((ν r + ν s - 2 * r : ℕ) : ℤ) := by omega
      simpa only [he] using h
    · exact L.normCongruenceIndex_gap_minimum_odd D hrs hodd
    · exact L.normCongruenceIndex_gap_minimum_odd_eq D hrs hodd

end LocalDensityMass.BasedLattice
