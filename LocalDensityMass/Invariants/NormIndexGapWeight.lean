import LocalDensityMass.Invariants.NormIndexGapOdd
import LocalDensityMass.Invariants.NormIndexGap
import LocalDensityMass.Lattice.ScalarWeightFormula
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalInvariants
import LocalDensityMass.Lattice.OrthogonalSums
import LocalDensityMass.Foundations.LatticeTheory.FundamentalGap
import LocalDensityMass.Invariants.QuadraticDefect

/-! The lower weight bound and weight equality in the Jordan gap. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "hπ" => D.uniformizer_irreducible
local notation "ν" => L.canonicalNormExponent π hπ
local notation "ω" => L.canonicalWeightExponent π hπ
local notation "𝒥" => L.finiteModularAssembly π hπ
local notation "B" => BasedOrthogonalDecomposition.blockRange
  (FiniteModularAssembly.decomposition 𝒥)

private theorem map_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A F a ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective A F).ne ha

section BlockMinimum
local notation "b" => FiniteModularAssembly.blockNormGenerator 𝒥 hπ

theorem canonicalWeightExponent_block_minimum (i : ℕ) :
    ∃ p : (𝒥).index,
      (∀ j, (2 * (i - (𝒥).scale p) : ℕ) + L.normExponent (B p) π hπ ≤
        (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ) ∧
      (ω i : ℕ∞) = L.scalarWeightMinimum D B
        (fun j => i - (𝒥).scale j) b p := by
  letI : Nonempty (𝒥).index := (𝒥).decomposition.index_nonempty
  obtain ⟨p, hp⟩ := L.scalarSum_exists_minimizer D B (fun j => i - (𝒥).scale j)
  refine ⟨p, hp, ?_⟩
  rw [L.canonicalWeightExponent_spec π hπ i, L.pairingLattice_finiteModular π hπ i]
  exact L.scalarSum_weightExponent D B (𝒥).decomposition.orthogonalFamily _ b
    ((𝒥).blockNormGenerator_spec hπ) p ((𝒥).blockNormGenerator_ne_zero hπ p) hp

end BlockMinimum

theorem jordanGap_scale_split {r s : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (j : (𝒥).index) : (𝒥).scale j ≤ r ∨ s ≤ (𝒥).scale j := by
  by_cases hj : (𝒥).scale j ≤ r
  · exact Or.inl hj
  · right
    by_contra hs
    exact hrs.2.2.2 _ (L.scale_mem_jordanScales D j) (by omega) (by omega)

include D in
private theorem defect_add_le (x y : F) :
    QuadraticDefect.ideal (A := A) (x + y) ≤
      QuadraticDefect.ideal x + FractionalIdeal.spanSingleton A⁰ y := by
  by_cases hy : y = 0
  · simp [hy]
  have hK : FractionalIdeal.spanSingleton A⁰ y ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy
  have h := QuadraticDefect.ideal_add_mod π hπ x y
    (FractionalIdeal.spanSingleton A⁰ y) hK
    (FractionalIdeal.mem_spanSingleton_self A⁰ y)
  exact (show QuadraticDefect.ideal (A := A) (x + y) ≤
    QuadraticDefect.ideal (x + y) + FractionalIdeal.spanSingleton A⁰ y from
      le_sup_left).trans_eq h

private theorem integral_square_defect_le (x : F) (t : A) :
    QuadraticDefect.ideal (A := A) (x * (algebraMap A F t) ^ 2) ≤
      QuadraticDefect.ideal x := by
  by_cases ht : t = 0
  · have hz : QuadraticDefect.ideal (A := A) (0 : F) = 0 := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (QuadraticDefect.ideal_square (A := A) (0 : F))
    simp only [ht, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, hz]
    exact bot_le
  rw [QuadraticDefect.ideal_square_mul x _ (map_ne_zero ht)]
  have hI : FractionalIdeal.spanSingleton A⁰ ((algebraMap A F t) ^ 2) ≤ 1 := by
    apply FractionalIdeal.spanSingleton_le_iff_mem.mpr
    exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨t ^ 2, by rw [map_pow]⟩
  simpa only [one_mul] using mul_le_mul_left hI (QuadraticDefect.ideal (A := A) x)

private theorem weighted_defect_coe (a : A) (ha : a ≠ 0) (c : F) (hc : c ≠ 0) :
    ((Ideal.span {a} * QuadraticDefect.normalizedIdeal (A := A)
      (algebraMap A F a / c) : Ideal A) : FractionalIdeal A⁰ F) =
      FractionalIdeal.spanSingleton A⁰ c * QuadraticDefect.ideal (algebraMap A F a / c) := by
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
    QuadraticDefect.ideal_recover _ (div_ne_zero (map_ne_zero ha) hc),
    ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
  congr 1
  field_simp [hc]

theorem normGroup_defect_lower_bound (S : Submodule A (Fin n → A))
    {a b : A} (ha : L.IsNormGenerator S a) (ha0 : a ≠ 0)
    (hb : b ∈ L.normGroup S) (hb0 : b ≠ 0) {c : F} (hc : c ≠ 0) :
    min ((IsDiscreteValuationRing.addVal A a : ℕ∞) +
      QuadraticDefect.exponent π hπ (algebraMap A F a / c))
      (L.weightExponent S π hπ) ≤
      (IsDiscreteValuationRing.addVal A b : ℕ∞) +
        QuadraticDefect.exponent π hπ (algebraMap A F b / c) := by
  obtain ⟨t, w, hw, he⟩ := (L.normGroupDecomposition_of_generator S D ha b).mp hb
  have hratio : algebraMap A F b / c =
      (algebraMap A F a / c) * (algebraMap A F t) ^ 2 + algebraMap A F w / c := by
    rw [he, map_add, map_mul, map_pow]
    ring
  have hdef : QuadraticDefect.ideal (A := A) (algebraMap A F b / c) ≤
      QuadraticDefect.ideal (algebraMap A F a / c) +
        FractionalIdeal.spanSingleton A⁰ (algebraMap A F w / c) := by
    rw [hratio]
    have hsq : QuadraticDefect.ideal (A := A)
        ((algebraMap A F a / c) * (algebraMap A F t) ^ 2) ≤
        QuadraticDefect.ideal (algebraMap A F a / c) :=
      integral_square_defect_le (A := A) (F := F) (algebraMap A F a / c) t
    calc
      _ ≤ QuadraticDefect.ideal (A := A)
          ((algebraMap A F a / c) * (algebraMap A F t) ^ 2) +
          FractionalIdeal.spanSingleton A⁰ (algebraMap A F w / c) :=
        defect_add_le (A := A) (F := F) D
          ((algebraMap A F a / c) * (algebraMap A F t) ^ 2) (algebraMap A F w / c)
      _ ≤ _ := sup_le (hsq.trans le_sup_left) le_sup_right
  have hI : Ideal.span {b} * QuadraticDefect.normalizedIdeal (A := A)
      (algebraMap A F b / c) ≤
      Ideal.span {a} * QuadraticDefect.normalizedIdeal (algebraMap A F a / c) +
        L.weightIdeal S π := by
    apply (FractionalIdeal.coeIdeal_le_coeIdeal F).mp
    change _ ≤ ((Ideal.span {a} * QuadraticDefect.normalizedIdeal
      (algebraMap A F a / c) ⊔ L.weightIdeal S π : Ideal A) : FractionalIdeal A⁰ F)
    rw [weighted_defect_coe b hb0 c hc, FractionalIdeal.coeIdeal_sup,
      weighted_defect_coe a ha0 c hc]
    calc
      _ ≤ FractionalIdeal.spanSingleton A⁰ c *
          (QuadraticDefect.ideal (algebraMap A F a / c) +
            FractionalIdeal.spanSingleton A⁰ (algebraMap A F w / c)) :=
        mul_le_mul_right hdef _
      _ = FractionalIdeal.spanSingleton A⁰ c *
          QuadraticDefect.ideal (algebraMap A F a / c) +
          FractionalIdeal.spanSingleton A⁰ (algebraMap A F w) := by
        rw [mul_add, FractionalIdeal.spanSingleton_mul_spanSingleton,
          show c * (algebraMap A F w / c) = algebraMap A F w by field_simp [hc]]
      _ ≤ _ := by
        have hwI : FractionalIdeal.spanSingleton A⁰ (algebraMap A F w) ≤
            (L.weightIdeal S π : FractionalIdeal A⁰ F) :=
          FractionalIdeal.spanSingleton_le_iff_mem.mpr
            ((FractionalIdeal.mem_coeIdeal A⁰).mpr ⟨w, hw, rfl⟩)
        exact sup_le le_sup_left (hwI.trans le_sup_right)
  have h := (DVR.idealExponent_le_iff π hπ _ _).mpr hI
  simpa only [DVR.idealExponent_add, DVR.idealExponent_mul,
    DVR.idealExponent_span_eq_addVal, QuadraticDefect.exponent, weightExponent] using h

local notation "b" => FiniteModularAssembly.blockNormGenerator 𝒥 hπ

private def blockNu (j : (𝒥).index) : ℕ := (L.normExponent (B j) π hπ).toNat

private theorem blockNu_spec (j : (𝒥).index) :
    (L.blockNu D j : ℕ∞) = L.normExponent (B j) π hπ :=
  ENat.coe_toNat ((L.normExponent_finite_iff _ π hπ).mpr ((𝒥).blockRange_normIdeal_ne_bot j))

private def normTerm (i : ℕ) (j : (𝒥).index) : ℕ :=
  2 * (i - (𝒥).scale j) + L.blockNu D j

private theorem normTerm_spec (i : ℕ) (j : (𝒥).index) :
    (L.normTerm D i j : ℕ∞) =
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ := by
  simp only [normTerm, Nat.cast_add, L.blockNu_spec]

private theorem norm_le_term (i : ℕ) (j : (𝒥).index) : ν i ≤ L.normTerm D i j := by
  have h : (ν i : ℕ∞) ≤ (L.normTerm D i j : ℕ∞) := by
    rw [L.normTerm_spec, L.canonicalNormExponent_block_minimum]
    exact iInf_le _ j
  exact_mod_cast h

private theorem norm_eq_term {i : ℕ} {p : (𝒥).index}
    (hp : ∀ j, (2 * (i - (𝒥).scale p) : ℕ) + L.normExponent (B p) π hπ ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ) :
    ν i = L.normTerm D i p := by
  have h : (ν i : ℕ∞) = (L.normTerm D i p : ℕ∞) := by
    rw [L.normTerm_spec, L.canonicalNormExponent_block_minimum]
    exact le_antisymm (iInf_le _ p) (le_iInf hp)
  exact_mod_cast h

private def scaledBlockGenerator (i : ℕ) (j : (𝒥).index) : A :=
  (π ^ (i - (𝒥).scale j)) ^ 2 * b j

private theorem block_le_pairing (i : ℕ) (j : (𝒥).index) :
    L.scalarLattice (B j) (π ^ (i - (𝒥).scale j)) ≤ L.pairingLattice π i := by
  rw [L.pairingLattice_finiteModular]
  exact le_iSup (fun k : (𝒥).index =>
    L.scalarLattice (B k) (π ^ (i - (𝒥).scale k))) j

private theorem scaled_mem (i : ℕ) (j : (𝒥).index) :
    L.scaledBlockGenerator D i j ∈ L.normGroup (L.pairingLattice π i) := by
  apply L.normGroup_mono (L.block_le_pairing D i j)
  exact (L.mem_normGroup_scalarLattice _ _ _).mpr
    ⟨b j, ((𝒥).blockNormGenerator_spec hπ j).1, rfl⟩

private theorem scaled_ne_zero (i : ℕ) (j : (𝒥).index) :
    L.scaledBlockGenerator D i j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (D.uniformizer_irreducible.ne_zero)))
    ((𝒥).blockNormGenerator_ne_zero hπ j)

private theorem factor_of_addVal {a : A} (ha : a ≠ 0) (k : ℕ)
    (hk : IsDiscreteValuationRing.addVal A a = (k : ℕ∞)) : ∃ u : Aˣ, a = (u : A) * π ^ k := by
  obtain ⟨j, u, hj⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hjk : j = k := ENat.coe_inj.mp
    ((IsDiscreteValuationRing.addVal_def a u hπ j hj).symm.trans hk)
  exact ⟨u, by simpa only [hjk] using hj⟩

private theorem block_value (j : (𝒥).index) :
    IsDiscreteValuationRing.addVal A (b j) = (L.blockNu D j : ℕ∞) := by
  rw [L.blockNu_spec]
  exact ((𝒥).blockNormGenerator_spec hπ j).valuation L _ π hπ

private theorem scaled_value (i : ℕ) (j : (𝒥).index) :
    IsDiscreteValuationRing.addVal A (L.scaledBlockGenerator D i j) =
      (L.normTerm D i j : ℕ∞) := by
  obtain ⟨u, hu⟩ := factor_of_addVal D ((𝒥).blockNormGenerator_ne_zero hπ j) _
    (L.block_value D j)
  apply IsDiscreteValuationRing.addVal_def _ u hπ
  dsimp [scaledBlockGenerator, normTerm]
  rw [hu, pow_add, ← pow_mul, Nat.mul_comm (i - (𝒥).scale j) 2]
  ring

private theorem generator_at_term {i : ℕ} (j : (𝒥).index)
    (hν : ν i = L.normTerm D i j) :
    L.IsNormGenerator (L.pairingLattice π i) (L.scaledBlockGenerator D i j) := by
  refine ⟨L.scaled_mem D i j, ?_⟩
  obtain ⟨u, hu⟩ := factor_of_addVal D (L.scaled_ne_zero D i j) (ν i)
    (by rw [L.scaled_value, hν])
  rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, L.canonicalNormIdeal_eq]

theorem gap_minimizer_generator_left {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s)
    {p : (𝒥).index}
    (hp : ∀ j, (2 * (i - (𝒥).scale p) : ℕ) + L.normExponent (B p) π hπ ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ)
    (hps : (𝒥).scale p ≤ r) :
    L.IsNormGenerator (L.pairingLattice π r) ((π ^ (r - (𝒥).scale p)) ^ 2 * b p) ∧
      ν i = ν r + 2 * (i - r) := by
  have hi := L.norm_eq_term D hp
  have hr := L.norm_le_term D r p
  have hg := L.canonicalNormExponent_gap D hrs hri his
  have ht : L.normTerm D i p = L.normTerm D r p + 2 * (i - r) := by
    dsimp [normTerm]
    omega
  have he : ν r = L.normTerm D r p := by omega
  exact ⟨L.generator_at_term D p he, by omega⟩

theorem gap_minimizer_generator_right {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s)
    {p : (𝒥).index}
    (hp : ∀ j, (2 * (i - (𝒥).scale p) : ℕ) + L.normExponent (B p) π hπ ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ)
    (hps : s ≤ (𝒥).scale p) :
    L.IsNormGenerator (L.pairingLattice π s) (b p) ∧ ν i = ν s := by
  have hi := L.norm_eq_term D hp
  have hs := L.norm_le_term D s p
  have hg := L.canonicalNormExponent_gap D hrs hri his
  have ht : L.normTerm D i p = L.normTerm D s p := by dsimp [normTerm]; omega
  have he : ν s = L.normTerm D s p := by omega
  have h := L.generator_at_term D p he
  simpa only [scaledBlockGenerator, Nat.sub_eq_zero_of_le hps, pow_zero, one_pow, one_mul]
    using And.intro h (show ν i = ν s by omega)

private theorem weight_le_term (i : ℕ) (j : (𝒥).index) :
    (ω i : ℕ∞) ≤ (2 * (i - (𝒥).scale j) : ℕ) + L.weightExponent (B j) π hπ := by
  have h := (DVR.idealExponent_le_iff π hπ _ _).mpr
    (L.weightIdeal_mono (L.block_le_pairing D i j) π)
  change L.weightExponent (L.pairingLattice π i) π hπ ≤
    L.weightExponent (L.scalarLattice (B j) (π ^ (i - (𝒥).scale j))) π hπ at h
  simpa only [L.weightExponent_scalarLattice D, ← L.canonicalWeightExponent_spec π hπ i] using h

theorem gap_weight_term_ge {r s i : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (hri : r ≤ i) (his : i ≤ s) (j : (𝒥).index) :
    min ((ω r + 2 * (i - r) : ℕ) : ℕ∞) (ω s : ℕ∞) ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.weightExponent (B j) π hπ := by
  rcases L.jordanGap_scale_split D hrs j with hj | hj
  · have h := add_le_add_right (L.weight_le_term D r j) ((2 * (i - r) : ℕ) : ℕ∞)
    have hk : 2 * (i - (𝒥).scale j) = 2 * (r - (𝒥).scale j) + 2 * (i - r) := by omega
    apply (min_le_left _ _).trans
    simpa only [hk, Nat.cast_add, add_assoc, add_left_comm, add_comm] using h
  · have h := L.weight_le_term D s j
    have hs : s - (𝒥).scale j = 0 := Nat.sub_eq_zero_of_le hj
    have hi : i - (𝒥).scale j = 0 := by omega
    apply (min_le_right _ _).trans
    simpa only [hs, hi, Nat.mul_zero, Nat.cast_zero, zero_add] using h

private theorem defect_scaled_num (a : A) (c : F) (hc : c ≠ 0) (k : ℕ) :
    QuadraticDefect.exponent π hπ (algebraMap A F ((π ^ k) ^ 2 * a) / c) =
      QuadraticDefect.exponent π hπ (algebraMap A F a / c) := by
  have hπF := map_ne_zero (F := F) (D.uniformizer_irreducible.ne_zero)
  have he : algebraMap A F ((π ^ k) ^ 2 * a) / c =
      (algebraMap A F a / c) * ((algebraMap A F π) ^ k) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
    ring
  rw [he, QuadraticDefect.exponent_square_mul π hπ _ _ (pow_ne_zero _ hπF)]

private theorem defect_scaled_ratio (u v : ℕ) (j p : (𝒥).index) :
    QuadraticDefect.exponent π hπ
      (algebraMap A F (L.scaledBlockGenerator D u j) /
        algebraMap A F (L.scaledBlockGenerator D v p)) =
      QuadraticDefect.exponent π hπ (algebraMap A F (b j) / algebraMap A F (b p)) := by
  have hπF := map_ne_zero (F := F) (D.uniformizer_irreducible.ne_zero)
  unfold scaledBlockGenerator QuadraticDefect.exponent
  simp only [map_mul, map_pow]
  rw [QuadraticDefect.normalizedIdeal_square_ratio _ _ _ _
    (map_ne_zero ((𝒥).blockNormGenerator_ne_zero hπ p))
    (pow_ne_zero _ hπF) (pow_ne_zero _ hπF)]

private theorem defect_symm (a c : F) (ha : a ≠ 0) (hc : c ≠ 0) :
    QuadraticDefect.exponent (A := A) π hπ (a / c) =
      QuadraticDefect.exponent π hπ (c / a) := by
  have he : (a / c) * ((a / c)⁻¹) ^ 2 = c / a := by field_simp [ha, hc] <;> ring
  have h := QuadraticDefect.exponent_square_mul (A := A) π hπ (a / c)
    ((a / c)⁻¹) (inv_ne_zero (div_ne_zero ha hc))
  simpa only [he] using h.symm

private theorem shifted_min_bound (u w k : ℕ) (d f : ℕ∞)
    (h : min ((u : ℕ∞) + d) (w : ℕ∞) ≤ (u : ℕ∞) + f) :
    min (((u + k : ℕ) : ℕ∞) + d) ((w + k : ℕ) : ℕ∞) ≤
      ((u + k : ℕ) : ℕ∞) + f := by
  rcases le_total ((u : ℕ∞) + d) (w : ℕ∞) with hw | hw
  · rw [min_eq_left hw] at h
    apply (min_le_left _ _).trans
    simpa only [Nat.cast_add, add_assoc, add_left_comm, add_comm] using
      add_le_add_right h (k : ℕ∞)
  · rw [min_eq_right hw] at h
    apply (min_le_right _ _).trans
    simpa only [Nat.cast_add, add_assoc, add_left_comm, add_comm] using
      add_le_add_right h (k : ℕ∞)

theorem gap_defect_term_ge {r s i : ℕ} (hrs : L.ConsecutiveJordanScales D r s)
    (hri : r ≤ i) (his : i ≤ s) {p : (𝒥).index}
    (hp : ∀ j, (2 * (i - (𝒥).scale p) : ℕ) + L.normExponent (B p) π hπ ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ)
    (j : (𝒥).index) :
    min (min ((ω r + 2 * (i - r) : ℕ) : ℕ∞) (ω s : ℕ∞))
      (((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) + L.canonicalGapDefect D r s) ≤
      (2 * (i - (𝒥).scale j) : ℕ) + L.normExponent (B j) π hπ +
        QuadraticDefect.exponent π hπ (algebraMap A F (b j) / algebraMap A F (b p)) := by
  let δ := L.canonicalGapDefect D r s
  let T : ℕ∞ := min (min ((ω r + 2 * (i - r) : ℕ) : ℕ∞) (ω s : ℕ∞))
    (((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) + δ)
  have hTw : T ≤ ((ω r + 2 * (i - r) : ℕ) : ℕ∞) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hTs : T ≤ (ω s : ℕ∞) := (min_le_left _ _).trans (min_le_right _ _)
  have hTd : T ≤ ((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) + δ := min_le_right _ _
  have hν := L.canonicalNormExponent_gap D hrs hri his
  have hbP := (𝒥).blockNormGenerator_ne_zero hπ p
  have hbJ := (𝒥).blockNormGenerator_ne_zero hπ j
  have haR := L.canonicalNormGenerator_ne_zero π hπ r
  have haS := L.canonicalNormGenerator_ne_zero π hπ s
  have hcP := map_ne_zero (F := F) hbP
  have hcR := map_ne_zero (F := F) haR
  have hcS := map_ne_zero (F := F) haS
  have hbval := L.block_value D j
  have hji := L.normTerm_spec D i j
  change T ≤ _
  rw [← hji]
  rcases L.jordanGap_scale_split D hrs p with hpL | hpR <;>
    rcases L.jordanGap_scale_split D hrs j with hjL | hjR
  · obtain ⟨hg, hni⟩ := L.gap_minimizer_generator_left D hrs hri his hp hpL
    change L.IsNormGenerator (L.pairingLattice π r) (L.scaledBlockGenerator D r p) at hg
    have h := L.weightExponent_le_normGroup_defect D _ hg
      (L.scaled_ne_zero D r p) (L.scaled_mem D r j) (L.scaled_ne_zero D r j)
    rw [← L.canonicalWeightExponent_spec π hπ r, L.scaled_value,
      L.defect_scaled_ratio] at h
    have ht : L.normTerm D i j = L.normTerm D r j + 2 * (i - r) := by
      dsimp [normTerm]
      omega
    apply hTw.trans
    have hh := add_le_add_right h ((2 * (i - r) : ℕ) : ℕ∞)
    simpa only [ht, Nat.cast_add, add_assoc, add_left_comm, add_comm] using hh
  · obtain ⟨hgp, hni⟩ := L.gap_minimizer_generator_left D hrs hri his hp hpL
    change L.IsNormGenerator (L.pairingLattice π r) (L.scaledBlockGenerator D r p) at hgp
    have hXY : ν r + 2 * (i - r) ≤ ν s := by omega
    have hmemJ : b j ∈ L.normGroup (L.pairingLattice π s) := by
      simpa only [scaledBlockGenerator, Nat.sub_eq_zero_of_le hjR, pow_zero,
        one_pow, one_mul] using L.scaled_mem D s j
    have hS := L.normGroup_defect_lower_bound D _ (L.canonicalNormGenerator_spec π hπ s)
      haS hmemJ hbJ hcP
    rw [← L.canonicalWeightExponent_spec π hπ s,
      L.canonicalNormGenerator_valuation, hbval] at hS
    let ε := QuadraticDefect.exponent π hπ
      (algebraMap A F (L.canonicalNormGenerator π hπ s) / algebraMap A F (b p))
    have hR := L.normGroup_defect_lower_bound D _ (L.canonicalNormGenerator_spec π hπ r)
      haR hgp.1 (L.scaled_ne_zero D r p) hcS
    rw [← L.canonicalWeightExponent_spec π hπ r,
      L.canonicalNormGenerator_valuation, L.scaled_value] at hR
    simp only [scaledBlockGenerator] at hR
    rw [defect_scaled_num D _ _ hcS] at hR
    have hpval := hgp.valuation L _ π hπ
    rw [L.scaled_value, ← L.canonicalNormExponent_spec π hπ r] at hpval
    have hpcast : (L.normTerm D r p : ℕ∞) = (ν r : ℕ∞) := hpval
    rw [hpcast, defect_symm D _ _ hcP hcS] at hR
    change min ((ν r : ℕ∞) + δ) (ω r : ℕ∞) ≤ (ν r : ℕ∞) + ε at hR
    have hshift := shifted_min_bound (ν r) (ω r) (ν s - ν r) δ ε hR
    have he : ν r + (ν s - ν r) = ν s := by omega
    rw [he] at hshift
    have hTε : T ≤ (ν s : ℕ∞) + ε := by
      apply (le_min ?_ ?_).trans hshift
      · simpa only [max_eq_right hXY] using hTd
      · apply hTw.trans
        exact_mod_cast (show ω r + 2 * (i - r) ≤ ω r + (ν s - ν r) by omega)
    have ht : L.normTerm D i j = L.blockNu D j := by dsimp [normTerm]; omega
    rw [ht]
    exact (le_min hTε hTs).trans hS
  · obtain ⟨hgp, hni⟩ := L.gap_minimizer_generator_right D hrs hri his hp hpR
    have hYX : ν s ≤ ν r + 2 * (i - r) := by omega
    have hR := L.normGroup_defect_lower_bound D _ (L.canonicalNormGenerator_spec π hπ r)
      haR (L.scaled_mem D r j) (L.scaled_ne_zero D r j) hcP
    rw [← L.canonicalWeightExponent_spec π hπ r,
      L.canonicalNormGenerator_valuation, L.scaled_value] at hR
    simp only [scaledBlockGenerator] at hR
    rw [defect_scaled_num D _ _ hcP] at hR
    let ε := QuadraticDefect.exponent π hπ
      (algebraMap A F (L.canonicalNormGenerator π hπ r) / algebraMap A F (b p))
    have hS := L.normGroup_defect_lower_bound D _ (L.canonicalNormGenerator_spec π hπ s)
      haS hgp.1 hbP hcR
    rw [← L.canonicalWeightExponent_spec π hπ s,
      L.canonicalNormGenerator_valuation] at hS
    have hpval := hgp.valuation L _ π hπ
    rw [← L.canonicalNormExponent_spec π hπ s] at hpval
    rw [hpval, defect_symm D _ _ hcS hcR, defect_symm D _ _ hcP hcR] at hS
    change min ((ν s : ℕ∞) + δ) (ω s : ℕ∞) ≤ (ν s : ℕ∞) + ε at hS
    have hshift := shifted_min_bound (ν s) (ω s)
      (ν r + 2 * (i - r) - ν s) δ ε hS
    have he : ν s + (ν r + 2 * (i - r) - ν s) = ν r + 2 * (i - r) := by omega
    rw [he] at hshift
    have hTε : T ≤ ((ν r + 2 * (i - r) : ℕ) : ℕ∞) + ε := by
      apply (le_min ?_ ?_).trans hshift
      · simpa only [max_eq_left hYX] using hTd
      · apply hTs.trans
        exact_mod_cast (show ω s ≤ ω s + (ν r + 2 * (i - r) - ν s) by omega)
    have hcombine : min (((ν r + 2 * (i - r) : ℕ) : ℕ∞) + ε)
        ((ω r + 2 * (i - r) : ℕ) : ℕ∞) ≤
        (L.normTerm D i j : ℕ∞) + QuadraticDefect.exponent π hπ
          (algebraMap A F (b j) / algebraMap A F (b p)) := by
      have ht : L.normTerm D i j = L.normTerm D r j + 2 * (i - r) := by
        dsimp [normTerm]
        omega
      -- Shift the right-hand side as well. No cancellation at infinity.
      rcases le_total ((ν r : ℕ∞) + ε) (ω r : ℕ∞) with hw | hw
      · rw [min_eq_left hw] at hR
        apply (min_le_left _ _).trans
        simpa only [ht, Nat.cast_add, add_assoc, add_left_comm, add_comm] using
          add_le_add_right hR ((2 * (i - r) : ℕ) : ℕ∞)
      · rw [min_eq_right hw] at hR
        apply (min_le_right _ _).trans
        simpa only [ht, Nat.cast_add, add_assoc, add_left_comm, add_comm] using
          add_le_add_right hR ((2 * (i - r) : ℕ) : ℕ∞)
    exact (le_min hTε hTw).trans hcombine
  · obtain ⟨hg, hni⟩ := L.gap_minimizer_generator_right D hrs hri his hp hpR
    have hmemJ : b j ∈ L.normGroup (L.pairingLattice π s) := by
      simpa only [scaledBlockGenerator, Nat.sub_eq_zero_of_le hjR, pow_zero,
        one_pow, one_mul] using L.scaled_mem D s j
    have h := L.weightExponent_le_normGroup_defect D _ hg hbP hmemJ hbJ
    rw [← L.canonicalWeightExponent_spec π hπ s, hbval] at h
    have ht : L.normTerm D i j = L.blockNu D j := by dsimp [normTerm]; omega
    rw [ht]
    exact hTs.trans h

theorem canonicalWeightExponent_gap_ge {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s) :
    min (min ((ω r + 2 * (i - r) : ℕ) : ℕ∞) (ω s : ℕ∞))
      (((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) + L.canonicalGapDefect D r s) ≤
      (ω i : ℕ∞) := by
  obtain ⟨p, hp, he⟩ := L.canonicalWeightExponent_block_minimum D i
  rw [he]
  unfold scalarWeightMinimum
  apply le_min
  · apply le_iInf
    intro j
    exact (min_le_left _ _).trans (L.gap_weight_term_ge D hrs hri his j)
  · apply le_iInf
    intro j
    exact L.gap_defect_term_ge D hrs hri his hp j

theorem canonicalWeightExponent_gap {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s) :
    (ω i : ℕ∞) =
      min (min ((ω r + 2 * (i - r) : ℕ) : ℕ∞) (ω s : ℕ∞))
        (((max (ν r + 2 * (i - r)) (ν s) : ℕ) : ℕ∞) + L.canonicalGapDefect D r s) := by
  apply le_antisymm
  · apply le_min
    · apply le_min
      · exact_mod_cast L.canonicalWeightExponent_gap_le_left D hri
      · exact_mod_cast L.canonicalWeightExponent_gap_le_right D his
    · exact L.canonicalWeightExponent_gap_le_defect D hrs hri his
  · exact L.canonicalWeightExponent_gap_ge D hrs hri his

end LocalDensityMass.BasedLattice
