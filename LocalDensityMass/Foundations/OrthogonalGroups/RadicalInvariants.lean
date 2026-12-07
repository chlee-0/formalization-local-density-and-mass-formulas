import LocalDensityMass.Lattice.PairingRadical
import LocalDensityMass.Lattice.ScalarWeightFormula

/-! Source ν'_i/ω'_i, with finiteness proved before natural conversion.
The scalar minima retain the embedded block forms and extended
defects. They do not assert the separate unimodular residual parity lemma. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The radical lattice contains the scalar copy π A_i. -/
theorem pairingRadicalLattice_smul_mem (π : A) (i : ℕ)
    (x : L.pairingLattice π i) :
    π • (x : Fin n → A) ∈ L.pairingRadicalLattice π i :=
  L.jordanLayerAmbient_le_pairingRadicalLattice π i
    (L.pi_mem_jordanLayerDenominator π i x)

variable [CharZero A]

theorem pairingRadicalLattice_exists_norm_ne_zero {π : A} (hπ : π ≠ 0) (i : ℕ) :
    ∃ x : L.pairingRadicalLattice π i, L.Q x ≠ 0 := by
  obtain ⟨x,hx⟩ := L.pairingLattice_exists_norm_ne_zero hπ i
  refine ⟨⟨π • (x : Fin n → A), L.pairingRadicalLattice_smul_mem π i x⟩, ?_⟩
  simpa only [Submodule.coe_mk, QuadraticMap.map_smul, smul_eq_mul, pow_two] using
    mul_ne_zero (pow_ne_zero 2 hπ) hx

theorem pairingRadicalLattice_normIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.normIdeal (L.pairingRadicalLattice π i) ≠ ⊥ := by
  obtain ⟨x,hx⟩ := L.pairingRadicalLattice_exists_norm_ne_zero hπ i
  exact L.normIdeal_ne_bot_of_norm_ne_zero _ x hx

theorem pairingRadicalLattice_weightIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.weightIdeal (L.pairingRadicalLattice π i) π ≠ ⊥ := by
  obtain ⟨x,hx⟩ := L.pairingRadicalLattice_exists_norm_ne_zero hπ i
  exact L.weightIdeal_ne_bot_of_norm_ne_zero _ π x hx

variable [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

include hπ in
theorem pairingRadicalLattice_exists_represented_normGenerator (i : ℕ) :
    ∃ x : L.pairingRadicalLattice π i,
      L.IsNormGenerator (L.pairingRadicalLattice π i) (L.Q x) :=
  L.exists_represented_normGenerator _ π hπ
    (L.pairingRadicalLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem pairingRadicalLattice_normExponent_finite (i : ℕ) :
    L.normExponent (L.pairingRadicalLattice π i) π hπ ≠ ⊤ :=
  (L.normExponent_finite_iff _ π hπ).mpr
    (L.pairingRadicalLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem pairingRadicalLattice_weightExponent_finite (i : ℕ) :
    L.weightExponent (L.pairingRadicalLattice π i) π hπ ≠ ⊤ :=
  (not_congr (DVR.idealExponent_eq_top_iff π hπ _)).mpr
    (L.pairingRadicalLattice_weightIdeal_ne_bot hπ.ne_zero i)

/-- ν'_i from eq:beta-canonical-exponents. -/
def radicalNormExponent (i : ℕ) : ℕ :=
  (L.normExponent (L.pairingRadicalLattice π i) π hπ).toNat

/-- ω'_i from eq:beta-canonical-exponents. -/
def radicalWeightExponent (i : ℕ) : ℕ :=
  (L.weightExponent (L.pairingRadicalLattice π i) π hπ).toNat

theorem radicalNormExponent_spec (i : ℕ) :
    (L.radicalNormExponent π hπ i : ℕ∞) =
      L.normExponent (L.pairingRadicalLattice π i) π hπ :=
  ENat.coe_toNat (L.pairingRadicalLattice_normExponent_finite π hπ i)

theorem radicalWeightExponent_spec (i : ℕ) :
    (L.radicalWeightExponent π hπ i : ℕ∞) =
      L.weightExponent (L.pairingRadicalLattice π i) π hπ :=
  ENat.coe_toNat (L.pairingRadicalLattice_weightExponent_finite π hπ i)

theorem radicalNormIdeal_eq (i : ℕ) :
    L.normIdeal (L.pairingRadicalLattice π i) =
      Ideal.span {π^(L.radicalNormExponent π hπ i)} := by
  apply (DVR.idealExponent_eq_iff π hπ _ _).mp
  rw [DVR.idealExponent_span_pow, L.radicalNormExponent_spec]
  rfl

theorem radicalWeightIdeal_eq (i : ℕ) :
    L.weightIdeal (L.pairingRadicalLattice π i) π =
      Ideal.span {π^(L.radicalWeightExponent π hπ i)} := by
  apply (DVR.idealExponent_eq_iff π hπ _ _).mp
  rw [DVR.idealExponent_span_pow, L.radicalWeightExponent_spec]
  rfl

def radicalNormGenerator (i : ℕ) : A :=
  L.Q (Classical.choose (L.pairingRadicalLattice_exists_represented_normGenerator π hπ i) :
    L.pairingRadicalLattice π i)

theorem radicalNormGenerator_spec (i : ℕ) :
    L.IsNormGenerator (L.pairingRadicalLattice π i) (L.radicalNormGenerator π hπ i) :=
  Classical.choose_spec (L.pairingRadicalLattice_exists_represented_normGenerator π hπ i)

theorem radicalNormGenerator_ne_zero (i : ℕ) : L.radicalNormGenerator π hπ i ≠ 0 :=
  (L.radicalNormGenerator_spec π hπ i).ne_zero L _
    (L.pairingRadicalLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem radicalNormGenerator_valuation (i : ℕ) :
    IsDiscreteValuationRing.addVal A (L.radicalNormGenerator π hπ i) =
      (L.radicalNormExponent π hπ i : ℕ∞) := by
  rw [L.radicalNormExponent_spec]
  exact (L.radicalNormGenerator_spec π hπ i).valuation L _ π hπ

theorem radicalNormExponent_lower_bound (i : ℕ) :
    i+1 ≤ L.radicalNormExponent π hπ i := by
  have h := (DVR.idealExponent_antitone π hπ
    (L.pairingRadicalLattice_normIdeal_le π i))
  rw [DVR.idealExponent_span_pow] at h
  change (i+1 : ℕ∞) ≤ L.normExponent (L.pairingRadicalLattice π i) π hπ at h
  rw [← L.radicalNormExponent_spec] at h
  exact_mod_cast h

theorem radicalNormExponent_le_weightExponent (i : ℕ) :
    L.radicalNormExponent π hπ i ≤ L.radicalWeightExponent π hπ i := by
  have h := L.normExponent_le_weightExponent (L.pairingRadicalLattice π i) π hπ
  rw [← L.radicalNormExponent_spec, ← L.radicalWeightExponent_spec] at h
  exact_mod_cast h

theorem canonicalNormExponent_le_radical (i : ℕ) :
    L.canonicalNormExponent π hπ i ≤ L.radicalNormExponent π hπ i := by
  have h := DVR.idealExponent_antitone π hπ
    (L.normIdeal_mono (L.pairingRadicalLattice_le π i))
  change L.normExponent (L.pairingLattice π i) π hπ ≤
    L.normExponent (L.pairingRadicalLattice π i) π hπ at h
  rw [← L.radicalNormExponent_spec, ← L.canonicalNormExponent_spec] at h
  exact_mod_cast h

theorem canonicalWeightExponent_le_radical (i : ℕ) :
    L.canonicalWeightExponent π hπ i ≤ L.radicalWeightExponent π hπ i := by
  have h := DVR.idealExponent_antitone π hπ
    (L.weightIdeal_mono (L.pairingRadicalLattice_le π i) π)
  change L.weightExponent (L.pairingLattice π i) π hπ ≤
    L.weightExponent (L.pairingRadicalLattice π i) π hπ at h
  rw [← L.radicalWeightExponent_spec, ← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

/-- Scalar containment also bounds the change of both canonical exponents. -/
theorem radicalNormExponent_upper_bound (i : ℕ) :
    L.radicalNormExponent π hπ i ≤ 2 + L.canonicalNormExponent π hπ i := by
  have hi : L.scalarLattice (L.pairingLattice π i) π ≤ L.pairingRadicalLattice π i := by
    rintro x ⟨y,hy,rfl⟩
    exact L.pairingRadicalLattice_smul_mem π i ⟨y,hy⟩
  have h := DVR.idealExponent_antitone π hπ (L.normIdeal_mono hi)
  rw [L.normIdeal_scalarLattice, DVR.idealExponent_mul, DVR.idealExponent_span_pow] at h
  change L.normExponent (L.pairingRadicalLattice π i) π hπ ≤
    (2 : ℕ∞) + L.normExponent (L.pairingLattice π i) π hπ at h
  rw [← L.radicalNormExponent_spec, ← L.canonicalNormExponent_spec] at h
  exact_mod_cast h

theorem radicalWeightExponent_upper_bound (i : ℕ) :
    L.radicalWeightExponent π hπ i ≤ 2 + L.canonicalWeightExponent π hπ i := by
  have hi : L.scalarLattice (L.pairingLattice π i) π ≤ L.pairingRadicalLattice π i := by
    rintro x ⟨y,hy,rfl⟩
    exact L.pairingRadicalLattice_smul_mem π i ⟨y,hy⟩
  have h := DVR.idealExponent_antitone π hπ (L.weightIdeal_mono hi π)
  rw [L.weightIdeal_scalarLattice, DVR.idealExponent_mul, DVR.idealExponent_span_pow] at h
  change L.weightExponent (L.pairingRadicalLattice π i) π hπ ≤
    (2 : ℕ∞) + L.weightExponent (L.pairingLattice π i) π hπ at h
  rw [← L.radicalWeightExponent_spec, ← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

variable {π hπ}
namespace FiniteModularAssembly
variable {L}
variable (J : L.FiniteModularAssembly π)

/-- The source X_i increases precisely the occurring scale-i factor by one. -/
def radicalFactor (i : ℕ) (j : J.index) : ℕ :=
  if J.scale j = i then 1 else i-J.scale j

omit [IsDiscreteValuationRing A] in
theorem blockRange_normIdeal_ne_bot (j : J.index) :
    L.normIdeal (J.decomposition.blockRange j) ≠ ⊥ := by
  obtain ⟨x,hx⟩ := (J.decomposition.block j).exists_norm_ne_zero
  apply L.normIdeal_ne_bot_of_norm_ne_zero (J.decomposition.blockRange j)
    ⟨J.decomposition.embedding j x, ⟨x,rfl⟩⟩
  simpa only [Submodule.coe_mk, J.decomposition.restriction_norm] using hx

def blockNormGenerator (hπ : Irreducible π) (j : J.index) : A :=
  L.Q (Classical.choose (L.exists_represented_normGenerator
    (J.decomposition.blockRange j) π hπ (J.blockRange_normIdeal_ne_bot j)) :
    J.decomposition.blockRange j)

theorem blockNormGenerator_spec (hπ : Irreducible π) (j : J.index) :
    L.IsNormGenerator (J.decomposition.blockRange j) (J.blockNormGenerator hπ j) :=
  Classical.choose_spec (L.exists_represented_normGenerator
    (J.decomposition.blockRange j) π hπ (J.blockRange_normIdeal_ne_bot j))

theorem blockNormGenerator_ne_zero (hπ : Irreducible π) (j : J.index) :
    J.blockNormGenerator hπ j ≠ 0 :=
  (J.blockNormGenerator_spec hπ j).ne_zero L _ (J.blockRange_normIdeal_ne_bot j)

end FiniteModularAssembly

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

theorem radicalWeightExponent_bound (i : ℕ) :
    L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤
      D.ramificationIndex + L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i := by
  have h := le_trans (L.weightExponent_bound (L.pairingRadicalLattice D.uniformizer i) D)
    (add_le_add le_rfl (L.scaleExponent_le_normExponent
      (L.pairingRadicalLattice D.uniformizer i) D.uniformizer D.uniformizer_irreducible))
  rw [← L.radicalNormExponent_spec, ← L.radicalWeightExponent_spec] at h
  exact_mod_cast h

/-- The source value indicator applied to the X_i norm group. -/
theorem radicalNormGroup_valuation_criterion (i r : ℕ) :
    (∃ b ∈ L.normGroup (L.pairingRadicalLattice D.uniformizer i),
      IsDiscreteValuationRing.addVal A b = (r : ℕ∞)) ↔
    L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i ≤ r ∧
      ((r-L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i)%2 = 0 ∨
        L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤ r) := by
  obtain ⟨ν,u,heq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (L.radicalNormGenerator_ne_zero D.uniformizer D.uniformizer_irreducible i)
    D.uniformizer_irreducible
  have hν : ν = L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i :=
    ENat.coe_inj.mp ((IsDiscreteValuationRing.addVal_def _ u D.uniformizer_irreducible ν heq).symm.trans
      (L.radicalNormGenerator_valuation D.uniformizer D.uniformizer_irreducible i))
  subst ν
  exact L.normGroup_valuation_criterion (L.pairingRadicalLattice D.uniformizer i) D _ _ u
    (heq ▸ L.radicalNormGenerator_spec D.uniformizer D.uniformizer_irreducible i)
    (L.radicalWeightIdeal_eq D.uniformizer D.uniformizer_irreducible i) r

namespace FiniteModularAssembly
variable {L}
variable (J : L.FiniteModularAssembly D.uniformizer)

theorem radicalNormExponent_minimum (i : ℕ) :
    (L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
      ⨅ j, (2*J.radicalFactor i j : ℕ) +
        L.normExponent (J.decomposition.blockRange j) D.uniformizer D.uniformizer_irreducible := by
  rw [L.radicalNormExponent_spec,
    J.pairingRadicalLattice_jordan D.uniformizer_irreducible.ne_zero D.reduction D.reduction_kernel]
  exact L.scalarSum_normExponent D _ J.decomposition.orthogonalFamily (J.radicalFactor i)

/-- A minimizing block is constructed, and every block generator is nonzero. -/
theorem radicalWeightExponent_minimum (i : ℕ) :
    ∃ p : J.index,
      (∀ j, (2*J.radicalFactor i p : ℕ) +
        L.normExponent (J.decomposition.blockRange p) D.uniformizer D.uniformizer_irreducible ≤
        (2*J.radicalFactor i j : ℕ) +
        L.normExponent (J.decomposition.blockRange j) D.uniformizer D.uniformizer_irreducible) ∧
      (L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
        L.scalarWeightMinimum D J.decomposition.blockRange (J.radicalFactor i)
          (J.blockNormGenerator D.uniformizer_irreducible) p := by
  letI : Nonempty J.index := J.decomposition.index_nonempty
  obtain ⟨p,hp⟩ := L.scalarSum_exists_minimizer D J.decomposition.blockRange (J.radicalFactor i)
  refine ⟨p,hp,?_⟩
  rw [L.radicalWeightExponent_spec,
    J.pairingRadicalLattice_jordan D.uniformizer_irreducible.ne_zero D.reduction D.reduction_kernel]
  exact L.scalarSum_weightExponent D _ J.decomposition.orthogonalFamily _ _
    (J.blockNormGenerator_spec D.uniformizer_irreducible) p
    (J.blockNormGenerator_ne_zero D.uniformizer_irreducible p) hp

end FiniteModularAssembly

/-- Canonical norm minimum with Jordan coordinates constructed internally. -/
theorem canonicalRadicalNormExponent_minimum (i : ℕ) :
    let J := (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly
    (L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
      ⨅ j, (2*J.radicalFactor i j : ℕ) +
        L.normExponent (J.decomposition.blockRange j) D.uniformizer D.uniformizer_irreducible :=
  ((L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly).radicalNormExponent_minimum D i

/-- Canonical weight minimum with generators and a derived minimizer. -/
theorem canonicalRadicalWeightExponent_minimum (i : ℕ) :
    let J := (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly
    ∃ p : J.index,
      (∀ j, (2*J.radicalFactor i p : ℕ) +
        L.normExponent (J.decomposition.blockRange p) D.uniformizer D.uniformizer_irreducible ≤
        (2*J.radicalFactor i j : ℕ) +
        L.normExponent (J.decomposition.blockRange j) D.uniformizer D.uniformizer_irreducible) ∧
      (L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i : ℕ∞) =
        L.scalarWeightMinimum D J.decomposition.blockRange (J.radicalFactor i)
          (J.blockNormGenerator D.uniformizer_irreducible) p :=
  ((L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly).radicalWeightExponent_minimum D i

theorem pairingRadicalLattice_eq_pairing_of_missing (i : ℕ) (hi : i ∉ L.jordanScales D) :
    L.pairingRadicalLattice D.uniformizer i = L.pairingLattice D.uniformizer i := by
  let J := (L.jordanAssembly D.uniformizer D.uniformizer_irreducible).toFiniteModularAssembly
  have hj : ∀ j : J.index, J.scale j ≠ i := by
    intro j heq
    apply hi
    rw [L.jordanScales_eq D J]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,heq⟩
  rw [J.pairingRadicalLattice_jordan D.uniformizer_irreducible.ne_zero D.reduction D.reduction_kernel,
    J.decomposition.pairingLattice_jordan D.uniformizer D.uniformizer_irreducible.ne_zero
      J.scale J.modular]
  simp only [hj, if_false]

theorem radicalNormExponent_eq_of_missing (i : ℕ) (hi : i ∉ L.jordanScales D) :
    L.radicalNormExponent D.uniformizer D.uniformizer_irreducible i =
      L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i := by
  unfold radicalNormExponent canonicalNormExponent
  rw [L.pairingRadicalLattice_eq_pairing_of_missing D i hi]

theorem radicalWeightExponent_eq_of_missing (i : ℕ) (hi : i ∉ L.jordanScales D) :
    L.radicalWeightExponent D.uniformizer D.uniformizer_irreducible i =
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i := by
  unfold radicalWeightExponent canonicalWeightExponent
  rw [L.pairingRadicalLattice_eq_pairing_of_missing D i hi]

end LocalDensityMass.BasedLattice
