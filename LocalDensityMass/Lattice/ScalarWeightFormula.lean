import LocalDensityMass.Lattice.OrthogonalSums

/-! Scalar-sum weight exponents for orthogonal submodules. The defect
is the exponent of the normalized intersection; its separate
identification with a valuation supremum is not assumed. -/
noncomputable section
open nonZeroDivisors
namespace LocalDensityMass.QuadraticDefect
variable {A F : Type*} [CommRing A] [Field F] [Algebra A F] [IsFractionRing A F]

/-- The source scaled defect is q times the normalized defect ideal. -/
theorem scaled_eq_normalized (a q : F) (ha : a ≠ 0) :
    scaled (A := A) a q = FractionalIdeal.spanSingleton A⁰ q *
      (normalizedIdeal (A := A) (q/a) : FractionalIdeal A⁰ F) := by
  by_cases hq : q = 0
  · simp [hq]
  rw [scaled,ideal_recover (q/a) (div_ne_zero hq ha),← mul_assoc,
    FractionalIdeal.spanSingleton_mul_spanSingleton]
  congr 1
  field_simp

/-- Independent nonzero square factors do not alter the normalized ratio ideal. -/
theorem normalizedIdeal_square_ratio (a q r s : F) (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    normalizedIdeal (A := A) ((s^2*q)/(r^2*a)) = normalizedIdeal (q/a) := by
  have heq : (s^2*q)/(r^2*a) = (q/a)*(s/r)^2 := by field_simp
  rw [heq,normalizedIdeal_square_mul _ _ (div_ne_zero hs hr)]

end LocalDensityMass.QuadraticDefect

namespace LocalDensityMass.DVR
variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
variable (π : A) (hπ : Irreducible π)

/-- Finite ideal sums have the infimum exponent, including an empty family. -/
theorem idealExponent_sum {ι : Type*} [Fintype ι] (I : ι → Ideal A) :
    idealExponent π hπ (∑ j, I j) = ⨅ j, idealExponent π hπ (I j) := by
  classical
  have heq : (∑ j, I j) = ⨆ j, I j := by
    apply le_antisymm
    · apply Finset.sum_induction I (fun J => J ≤ ⨆ j, I j)
      · exact fun _ _ hx hy => sup_le hx hy
      · exact bot_le
      · exact fun j _ => le_iSup I j
    · apply iSup_le
      intro j
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      exact le_sup_right
  rw [heq,idealExponent_iSup]

/-- The exponent of two added ideals is the minimum of their exponents. -/
theorem idealExponent_add (I J : Ideal A) :
    idealExponent π hπ (I+J) = min (idealExponent π hπ I) (idealExponent π hπ J) := by
  apply le_antisymm
  · exact le_min (idealExponent_antitone π hπ le_sup_left)
      (idealExponent_antitone π hπ le_sup_right)
  · by_cases hIJ : idealExponent π hπ I ≤ idealExponent π hπ J
    · rw [min_eq_left hIJ]
      exact (idealExponent_le_iff π hπ _ _).mpr
        (sup_le le_rfl ((idealExponent_le_iff π hπ _ _).mp hIJ))
    · rw [min_eq_right (le_of_not_ge hIJ)]
      exact (idealExponent_le_iff π hπ _ _).mpr
        (sup_le ((idealExponent_le_iff π hπ _ _).mp (le_of_not_ge hIJ)) le_rfl)

end LocalDensityMass.DVR

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (D : LocalDensityMass.DyadicBase A κ)

/-- An integral weight candidate, expressed with unscaled normalized ratios. -/
def scalarWeightIdeal {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (k : ι → ℕ) (b : ι → A) (p : ι) : Ideal A :=
  (∑ j, Ideal.span {(D.uniformizer^(k j))^2}*L.weightIdeal (S j) D.uniformizer) +
  ∑ j, Ideal.span {(D.uniformizer^(k j))^2*b j}*
    QuadraticDefect.normalizedIdeal (A := A) (algebraMap A F (b j)/algebraMap A F (b p))

set_option maxRecDepth 2048 in
/-- The source weight formula at ideal level, with every scale and ratio derived. -/
theorem scalarSum_weightIdeal {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (k : ι → ℕ) (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j)) (p : ι)
    (hp : b p ≠ 0)
    (hmin : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.weightIdeal (⨆ j, L.scalarLattice (S j) (D.uniformizer^(k j))) D.uniformizer =
      L.scalarWeightIdeal D S k b p := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change L.fractionalWeight _ D.uniformizer =
    FractionalIdeal.coeIdealHom A⁰ F (L.scalarWeightIdeal D S k b p)
  rw [L.scalarSum_weight D S hS k b hb p hmin]
  unfold orthogonalWeightCandidate scalarWeightIdeal
  rw [map_add,map_sum,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    change (L.weightIdeal (L.scalarLattice (S j) (D.uniformizer^(k j))) D.uniformizer : FractionalIdeal A⁰ F) = _
    rw [L.weightIdeal_scalarLattice]
    rfl
  · apply Finset.sum_congr rfl
    intro j hj
    have hπF : algebraMap A F D.uniformizer ≠ 0 :=
      by simpa using (IsFractionRing.injective A F).ne D.uniformizer_irreducible.ne_zero
    have hpF : algebraMap A F (b p) ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hp
    have haF : algebraMap A F ((D.uniformizer^(k p))^2*b p) ≠ 0 := by
      simp only [map_mul,map_pow]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hπF)) hpF
    rw [QuadraticDefect.scaled_eq_normalized _ _ haF]
    change _ = ((Ideal.span {(D.uniformizer^(k j))^2*b j}*
      QuadraticDefect.normalizedIdeal (A := A) (algebraMap A F (b j)/algebraMap A F (b p)) : Ideal A) : FractionalIdeal A⁰ F)
    rw [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_span_singleton]
    congr 1
    simp only [map_mul,map_pow]
    rw [QuadraticDefect.normalizedIdeal_square_ratio _ _ _ _ hpF
      (pow_ne_zero _ hπF) (pow_ne_zero _ hπF)]

/-- The source second minimum, expressed in normalized ideal exponents. -/
def scalarWeightMinimum {ι : Type*}
    (S : ι → Submodule A (Fin n → A)) (k : ι → ℕ) (b : ι → A) (p : ι) : ℕ∞ :=
      min (⨅ j, ((2*k j : ℕ)+L.weightExponent (S j) D.uniformizer D.uniformizer_irreducible))
        (⨅ j, ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible+
          QuadraticDefect.exponent (A := A) D.uniformizer D.uniformizer_irreducible
            (algebraMap A F (b j)/algebraMap A F (b p))))

/-- Weight minimum in the extended ideal/defect exponents. No supremum premise. -/
theorem scalarSum_weightExponent {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (k : ι → ℕ) (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j)) (p : ι)
    (hp : b p ≠ 0)
    (hmin : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.weightExponent (⨆ j, L.scalarLattice (S j) (D.uniformizer^(k j)))
      D.uniformizer D.uniformizer_irreducible =
      L.scalarWeightMinimum D S k b p := by
  unfold scalarWeightMinimum
  unfold weightExponent
  rw [L.scalarSum_weightIdeal D S hS k b hb p hp hmin]
  unfold scalarWeightIdeal
  rw [DVR.idealExponent_add,DVR.idealExponent_sum,DVR.idealExponent_sum]
  congr 1
  · apply iInf_congr
    intro j
    rw [DVR.idealExponent_mul,← pow_mul,DVR.idealExponent_span_pow]
    simp only [Nat.mul_comm]
  · apply iInf_congr
    intro j
    rw [← Ideal.span_singleton_mul_span_singleton,DVR.idealExponent_mul,
      DVR.idealExponent_mul,← pow_mul,DVR.idealExponent_span_pow]
    rw [(hb j).exponent L (S j) D.uniformizer D.uniformizer_irreducible]
    simp only [Nat.mul_comm,normExponent,QuadraticDefect.exponent]

/-- The ideal candidate is independent of the minimizing index. -/
theorem scalarWeightIdeal_independent {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (k : ι → ℕ) (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j))
    (p q : ι) (hp : b p ≠ 0) (hq : b q ≠ 0)
    (hminp : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible))
    (hminq : ∀ j, ((2*k q : ℕ)+L.normExponent (S q) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.scalarWeightIdeal D S k b p = L.scalarWeightIdeal D S k b q :=
  (L.scalarSum_weightIdeal D S hS k b hb p hp hminp).symm.trans
    (L.scalarSum_weightIdeal D S hS k b hb q hq hminq)

/-- The second minimum is independent of the minimizing block. -/
theorem scalarWeightMinimum_independent {ι : Type*} [Fintype ι]
    (S : ι → Submodule A (Fin n → A)) (hS : L.OrthogonalFamily S)
    (k : ι → ℕ) (b : ι → A) (hb : ∀ j, L.IsNormGenerator (S j) (b j))
    (p q : ι) (hp : b p ≠ 0) (hq : b q ≠ 0)
    (hminp : ∀ j, ((2*k p : ℕ)+L.normExponent (S p) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible))
    (hminq : ∀ j, ((2*k q : ℕ)+L.normExponent (S q) D.uniformizer D.uniformizer_irreducible) ≤
      ((2*k j : ℕ)+L.normExponent (S j) D.uniformizer D.uniformizer_irreducible)) :
    L.scalarWeightMinimum D S k b p = L.scalarWeightMinimum D S k b q :=
  (L.scalarSum_weightExponent D S hS k b hb p hp hminp).symm.trans
    (L.scalarSum_weightExponent D S hS k b hb q hq hminq)

end LocalDensityMass.BasedLattice
