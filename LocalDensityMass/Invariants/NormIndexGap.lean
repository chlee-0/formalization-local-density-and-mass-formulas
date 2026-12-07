import LocalDensityMass.Invariants.NormIndexFormula
import LocalDensityMass.Foundations.LatticeTheory.ModularIteration
import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Foundations.OrthogonalGroups.RadicalInvariants
import LocalDensityMass.Lattice.OrthogonalSums
import LocalDensityMass.Lattice.ScalarWeightFormula
import Mathlib.Data.ENat.Lattice

/-! Defect-free Jordan-gap norm and index formulas (manuscript lines
1562–1604). The block infimum uses the canonical lattices of the Jordan
assembly. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "ν" => L.canonicalNormExponent π D.uniformizer_irreducible
local notation "ω" => L.canonicalWeightExponent π D.uniformizer_irreducible
local notation "𝒥" => L.finiteModularAssembly π D.uniformizer_irreducible

theorem canonicalNormExponent_block_minimum (i : ℕ) :
    (ν i : ℕ∞) = ⨅ j : (𝒥).index,
      ((2 * (i - (𝒥).scale j) : ℕ) +
        L.normExponent ((𝒥).decomposition.blockRange j) π D.uniformizer_irreducible) := by
  rw [L.canonicalNormExponent_spec, L.pairingLattice_finiteModular]
  exact L.scalarSum_normExponent D _ (𝒥).decomposition.orthogonalFamily _

theorem scale_mem_jordanScales (j : (𝒥).index) : (𝒥).scale j ∈ L.jordanScales D := by
  rw [L.jordanScales_eq D (𝒥)]
  exact Finset.mem_image_of_mem (𝒥).scale (Finset.mem_univ j)

private theorem gap_term {r s i a : ℕ} (hri : r ≤ i) (his : i ≤ s)
    (ha : a ≤ r ∨ s ≤ a) (b : ℕ∞) :
    (2 * (i - a) : ℕ) + b = min
      (((2 * (r - a) : ℕ) + b) + (2 * (i - r) : ℕ))
      ((2 * (s - a) : ℕ) + b) := by
  rcases ha with ha | ha
  · have hc : 2 * (i - a) = 2 * (r - a) + 2 * (i - r) := by omega
    have hc' : ((2 * (i - a) : ℕ) : ℕ∞) =
        ((2 * (r - a) : ℕ) : ℕ∞) + ((2 * (i - r) : ℕ) : ℕ∞) := by exact_mod_cast hc
    have hle : ((2 * (r - a) : ℕ) : ℕ∞) + ((2 * (i - r) : ℕ) : ℕ∞) ≤
        ((2 * (s - a) : ℕ) : ℕ∞) := by exact_mod_cast (show
          2 * (r - a) + 2 * (i - r) ≤ 2 * (s - a) by omega)
    have ht : ((2 * (r - a) : ℕ) + b) + (2 * (i - r) : ℕ) ≤
        (2 * (s - a) : ℕ) + b := by
      calc
        _ = (((2 * (r - a) : ℕ) : ℕ∞) + ((2 * (i - r) : ℕ) : ℕ∞)) + b := by ac_rfl
        _ ≤ ((2 * (s - a) : ℕ) : ℕ∞) + b := add_le_add hle le_rfl
    rw [min_eq_left ht, hc']
    ac_rfl
  · have hr : r - a = 0 := by omega
    have hi : i - a = 0 := by omega
    have hs : s - a = 0 := by omega
    simp only [hr, hi, hs, Nat.mul_zero, Nat.cast_zero, zero_add]
    exact (min_eq_right (le_add_of_nonneg_right zero_le)).symm

theorem canonicalNormExponent_gap {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i) (his : i ≤ s) :
    ν i = min (ν r + 2 * (i - r)) (ν s) := by
  let J := 𝒥
  let b : J.index → ℕ∞ := fun j =>
    L.normExponent (J.decomposition.blockRange j) π D.uniformizer_irreducible
  let t : ℕ → J.index → ℕ∞ := fun k j => (2 * (k - J.scale j) : ℕ) + b j
  have ht (k : ℕ) : (ν k : ℕ∞) = ⨅ j, t k j :=
    L.canonicalNormExponent_block_minimum D k
  have hsplit (j : J.index) : J.scale j ≤ r ∨ s ≤ J.scale j := by
    by_cases hj : J.scale j ≤ r
    · exact Or.inl hj
    · right
      by_contra hs
      exact hrs.2.2.2 (J.scale j) (L.scale_mem_jordanScales D j) (by omega) (by omega)
  have hterm (j : J.index) : t i j = min (t r j + (2 * (i - r) : ℕ)) (t s j) :=
    gap_term hri his (hsplit j) (b j)
  have hcast : (ν i : ℕ∞) =
      min ((ν r : ℕ∞) + (2 * (i - r) : ℕ)) (ν s : ℕ∞) := by
    calc
      (ν i : ℕ∞) = ⨅ j, t i j := ht i
      _ = ⨅ j, min (t r j + (2 * (i - r) : ℕ)) (t s j) := iInf_congr hterm
      _ = min ((⨅ j, t r j) + (2 * (i - r) : ℕ)) (⨅ j, t s j) := by
        simp only [iInf_inf_eq, ← ENat.iInf_add]
      _ = min ((ν r : ℕ∞) + (2 * (i - r) : ℕ)) (ν s : ℕ∞) := by
        rw [← ht r, ← ht s]
  apply ENat.natCast_inj.mp
  rw [(Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)).map_min, Nat.cast_add]
  exact hcast

theorem canonicalNormExponent_gap_bounds {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) :
    ν r ≤ ν s ∧ ν s ≤ ν r + 2 * (s - r) := by
  have hr := L.canonicalNormExponent_gap D hrs le_rfl hrs.2.2.1.le
  have hs := L.canonicalNormExponent_gap D hrs hrs.2.2.1.le le_rfl
  omega

theorem canonicalWeightExponent_mono (i : ℕ) : ω i ≤ ω (i + 1) := by
  have hW := L.weightIdeal_mono (L.pairingLattice_antitone π (Nat.le_succ i)) π
  have h := (DVR.idealExponent_le_iff π D.uniformizer_irreducible
    (L.weightIdeal (L.pairingLattice π i) π)
    (L.weightIdeal (L.pairingLattice π (i + 1)) π)).mpr hW
  change L.weightExponent (L.pairingLattice π i) π D.uniformizer_irreducible ≤
    L.weightExponent (L.pairingLattice π (i + 1)) π D.uniformizer_irreducible at h
  rw [← L.canonicalWeightExponent_spec π D.uniformizer_irreducible i,
    ← L.canonicalWeightExponent_spec π D.uniformizer_irreducible (i + 1)] at h
  exact_mod_cast h

theorem canonicalWeightExponent_step (i : ℕ) : ω (i + 1) ≤ ω i + 2 := by
  have hS : L.scalarLattice (L.pairingLattice π i) π ≤ L.pairingLattice π (i + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (L.mem_scalarLattice _ _ _).mp hx
    exact L.pairingLattice_pi_predecessor π (i + 1) (by simpa using hy)
  have hW := L.weightIdeal_mono hS π
  have h := (DVR.idealExponent_le_iff π D.uniformizer_irreducible
    (L.weightIdeal (L.pairingLattice π (i + 1)) π)
    (L.weightIdeal (L.scalarLattice (L.pairingLattice π i) π) π)).mpr hW
  change L.weightExponent (L.pairingLattice π (i + 1)) π D.uniformizer_irreducible ≤
    L.weightExponent (L.scalarLattice (L.pairingLattice π i) π) π D.uniformizer_irreducible at h
  have hs : L.weightExponent (L.scalarLattice (L.pairingLattice π i) π) π
      D.uniformizer_irreducible = (2 : ℕ∞) +
        L.weightExponent (L.pairingLattice π i) π D.uniformizer_irreducible := by
    simpa only [pow_one, Nat.mul_one, Nat.cast_ofNat] using
      L.weightExponent_scalarLattice D (L.pairingLattice π i) 1
  rw [hs, ← L.canonicalWeightExponent_spec π D.uniformizer_irreducible (i + 1),
    ← L.canonicalWeightExponent_spec π D.uniformizer_irreducible i] at h
  have hn : ω (i + 1) ≤ 2 + ω i := by exact_mod_cast h
  omega

theorem normCongruenceIndex_gap_formula (i : ℕ) :
    (L.normCongruenceIndex D i).toNat =
      max ((e + i - ν i + 1) / 2) (e + i - (ν i + ω i) / 2) := by
  rw [L.normCongruenceIndex_eq_formula D i]
  have hνω := L.canonicalNormExponent_le_weightExponent π D.uniformizer_irreducible i
  rcases L.canonicalWeight_parity_or_above D i with hp | hp <;> omega

theorem normCongruenceIndex_antitone_gap {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) (hri : r ≤ i)
    (hi : i + 1 ≤ r + (ν s - ν r) / 2) :
    (L.normCongruenceIndex D (i + 1)).toNat ≤ (L.normCongruenceIndex D i).toNat := by
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hrs' := hrs.2.2.1
  have his : i + 1 ≤ s := by omega
  have h0 := L.canonicalNormExponent_gap D hrs hri (show i ≤ s by omega)
  have h1 := L.canonicalNormExponent_gap D hrs (show r ≤ i + 1 by omega) his
  have hlin : ν (i + 1) = ν i + 2 := by omega
  have hw := L.canonicalWeightExponent_mono D i
  rw [L.normCongruenceIndex_gap_formula D (i + 1), L.normCongruenceIndex_gap_formula D i]
  omega

theorem normCongruenceIndex_monotone_gap {r s i : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s)
    (hi : r + (ν s - ν r + 1) / 2 ≤ i) (his : i + 1 ≤ s) :
    (L.normCongruenceIndex D i).toNat ≤ (L.normCongruenceIndex D (i + 1)).toNat := by
  obtain ⟨hν, hν'⟩ := L.canonicalNormExponent_gap_bounds D hrs
  have hri : r ≤ i := by omega
  have h0 := L.canonicalNormExponent_gap D hrs hri (show i ≤ s by omega)
  have h1 := L.canonicalNormExponent_gap D hrs (show r ≤ i + 1 by omega) his
  have hflat : ν i = ν s ∧ ν (i + 1) = ν s := by omega
  have hw := L.canonicalWeightExponent_step D i
  rw [L.normCongruenceIndex_gap_formula D i, L.normCongruenceIndex_gap_formula D (i + 1)]
  omega

end LocalDensityMass.BasedLattice
