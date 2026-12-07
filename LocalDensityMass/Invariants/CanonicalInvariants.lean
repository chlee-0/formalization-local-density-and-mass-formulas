import LocalDensityMass.Foundations.LocalFields.IdealValuation

/-! Nonzero norm ideals and norm generators on the canonical A_i/B_i.
The proof uses scalar copies of the lattice, not a Jordan splitting.
Characteristic zero is essential to recover h from the polar form 2h. -/

noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n)

/-- The canonical pairing lattice contains the scalar copy π^i L. -/
theorem pairingLattice_smul_mem (π : A) (i : ℕ) (x : Fin n → A) :
    π^i • x ∈ L.pairingLattice π i := by
  intro y
  simpa only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] using
    (dvd_mul_right (π^i) (L.h x y))

/-- The norm condition still admits a nonzero scalar copy of the full lattice. -/
theorem normLattice_smul_mem (π : A) (i : ℕ) (x : Fin n → A) :
    (2*π^i) • x ∈ L.normLattice π i := by
  refine ⟨?_, ?_⟩
  · simpa only [mul_smul] using
      (L.pairingLattice π i).smul_mem 2 (L.pairingLattice_smul_mem π i x)
  · rw [QuadraticMap.map_smul, smul_eq_mul]
    exact ⟨(2*π^i)*L.Q x, by ring⟩

variable [CharZero A]

/-- Generic nondegeneracy and positive rank rule out an identically zero Q. -/
theorem exists_norm_ne_zero : ∃ x : Fin n → A, L.Q x ≠ 0 := by
  by_contra hz
  push_neg at hz
  have hh : ∀ x y : Fin n → A, L.h x y = 0 := by
    intro x y
    have hp : 2*L.h x y = 0 := by
      rw [← L.Q_polar]
      simp only [QuadraticMap.polar, hz, sub_zero]
    exact (mul_eq_zero.mp hp).resolve_left two_ne_zero
  have hg : L.gram = 0 := by
    ext j k
    have hjk := hh (Pi.single j 1) (Pi.single k 1)
    simpa only [h, Matrix.toBilin'_single, Matrix.zero_apply] using hjk
  letI : Nonempty (Fin n) := ⟨⟨0, L.rank_pos⟩⟩
  apply L.generic_det_ne_zero
  simp [hg, Matrix.det_zero]

theorem pairingLattice_exists_norm_ne_zero {π : A} (hπ : π ≠ 0) (i : ℕ) :
    ∃ x : L.pairingLattice π i, L.Q x ≠ 0 := by
  obtain ⟨x, hx⟩ := L.exists_norm_ne_zero
  refine ⟨⟨π^i • x, L.pairingLattice_smul_mem π i x⟩, ?_⟩
  simpa only [Submodule.coe_mk, QuadraticMap.map_smul, smul_eq_mul, pow_two] using
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero i hπ)) hx

theorem normLattice_exists_norm_ne_zero {π : A} (hπ : π ≠ 0) (i : ℕ) :
    ∃ x : L.normLattice π i, L.Q x ≠ 0 := by
  obtain ⟨x, hx⟩ := L.exists_norm_ne_zero
  refine ⟨⟨(2*π^i) • x, L.normLattice_smul_mem π i x⟩, ?_⟩
  simpa only [Submodule.coe_mk, QuadraticMap.map_smul, smul_eq_mul, pow_two] using
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero (pow_ne_zero i hπ))) hx

omit [CharZero A] in
theorem normIdeal_ne_bot_of_norm_ne_zero (S : Submodule A (Fin n → A))
    (x : S) (hx : L.Q x ≠ 0) : L.normIdeal S ≠ ⊥ := by
  intro hz
  have h := L.norm_mem_normIdeal S x
  rw [hz] at h
  exact hx h

theorem pairingLattice_normIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.normIdeal (L.pairingLattice π i) ≠ ⊥ := by
  obtain ⟨x, hx⟩ := L.pairingLattice_exists_norm_ne_zero hπ i
  exact L.normIdeal_ne_bot_of_norm_ne_zero _ x hx

theorem normLattice_normIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.normIdeal (L.normLattice π i) ≠ ⊥ := by
  obtain ⟨x, hx⟩ := L.normLattice_exists_norm_ne_zero hπ i
  exact L.normIdeal_ne_bot_of_norm_ne_zero _ x hx

theorem weightIdeal_ne_bot_of_norm_ne_zero (S : Submodule A (Fin n → A))
    (π : A) (x : S) (hx : L.Q x ≠ 0) : L.weightIdeal S π ≠ ⊥ := by
  have hm : 2*L.Q x ∈ L.weightIdeal S π :=
    L.two_scaleIdeal_le_weightIdeal S π (Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self 2)
      (L.normIdeal_le_scaleIdeal S (L.norm_mem_normIdeal S x)))
  intro hz
  rw [hz] at hm
  exact mul_ne_zero two_ne_zero hx hm

theorem pairingLattice_weightIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.weightIdeal (L.pairingLattice π i) π ≠ ⊥ := by
  obtain ⟨x, hx⟩ := L.pairingLattice_exists_norm_ne_zero hπ i
  exact L.weightIdeal_ne_bot_of_norm_ne_zero _ π x hx

theorem normLattice_weightIdeal_ne_bot {π : A} (hπ : π ≠ 0) (i : ℕ) :
    L.weightIdeal (L.normLattice π i) π ≠ ⊥ := by
  obtain ⟨x, hx⟩ := L.normLattice_exists_norm_ne_zero hπ i
  exact L.weightIdeal_ne_bot_of_norm_ne_zero _ π x hx

variable [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)

include hπ in
theorem pairingLattice_exists_represented_normGenerator (i : ℕ) :
    ∃ x : L.pairingLattice π i,
      L.IsNormGenerator (L.pairingLattice π i) (L.Q x) :=
  L.exists_represented_normGenerator _ π hπ
    (L.pairingLattice_normIdeal_ne_bot hπ.ne_zero i)

include hπ in
theorem normLattice_exists_represented_normGenerator (i : ℕ) :
    ∃ x : L.normLattice π i,
      L.IsNormGenerator (L.normLattice π i) (L.Q x) :=
  L.exists_represented_normGenerator _ π hπ
    (L.normLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem pairingLattice_normExponent_finite (i : ℕ) :
    L.normExponent (L.pairingLattice π i) π hπ ≠ ⊤ :=
  (L.normExponent_finite_iff _ π hπ).mpr (L.pairingLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem normLattice_normExponent_finite (i : ℕ) :
    L.normExponent (L.normLattice π i) π hπ ≠ ⊤ :=
  (L.normExponent_finite_iff _ π hπ).mpr (L.normLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem pairingLattice_weightExponent_finite (i : ℕ) :
    L.weightExponent (L.pairingLattice π i) π hπ ≠ ⊤ := by
  exact (not_congr (LocalDensityMass.DVR.idealExponent_eq_top_iff π hπ _)).mpr
    (L.pairingLattice_weightIdeal_ne_bot hπ.ne_zero i)

theorem normLattice_weightExponent_finite (i : ℕ) :
    L.weightExponent (L.normLattice π i) π hπ ≠ ⊤ := by
  exact (not_congr (LocalDensityMass.DVR.idealExponent_eq_top_iff π hπ _)).mpr
    (L.normLattice_weightIdeal_ne_bot hπ.ne_zero i)

/-- Source ν_i; finiteness is proved before converting from ℕ∞. -/
def canonicalNormExponent (i : ℕ) : ℕ :=
  (L.normExponent (L.pairingLattice π i) π hπ).toNat

/-- Source ω_i, with the same proved finite-ideal interpretation. -/
def canonicalWeightExponent (i : ℕ) : ℕ :=
  (L.weightExponent (L.pairingLattice π i) π hπ).toNat

theorem canonicalNormExponent_spec (i : ℕ) :
    (L.canonicalNormExponent π hπ i : ℕ∞) =
      L.normExponent (L.pairingLattice π i) π hπ :=
  ENat.coe_toNat (L.pairingLattice_normExponent_finite π hπ i)

theorem canonicalWeightExponent_spec (i : ℕ) :
    (L.canonicalWeightExponent π hπ i : ℕ∞) =
      L.weightExponent (L.pairingLattice π i) π hπ :=
  ENat.coe_toNat (L.pairingLattice_weightExponent_finite π hπ i)

theorem canonicalNormIdeal_eq (i : ℕ) :
    L.normIdeal (L.pairingLattice π i) = Ideal.span {π^(L.canonicalNormExponent π hπ i)} := by
  apply (LocalDensityMass.DVR.idealExponent_eq_iff π hπ _ _).mp
  rw [LocalDensityMass.DVR.idealExponent_span_pow, L.canonicalNormExponent_spec]
  rfl

theorem canonicalWeightIdeal_eq (i : ℕ) :
    L.weightIdeal (L.pairingLattice π i) π = Ideal.span {π^(L.canonicalWeightExponent π hπ i)} := by
  apply (LocalDensityMass.DVR.idealExponent_eq_iff π hπ _ _).mp
  rw [LocalDensityMass.DVR.idealExponent_span_pow, L.canonicalWeightExponent_spec]
  rfl

/-- A chosen represented norm generator. No uniqueness is claimed. -/
def canonicalNormGenerator (i : ℕ) : A :=
  L.Q (Classical.choose (L.pairingLattice_exists_represented_normGenerator π hπ i) :
    L.pairingLattice π i)

theorem canonicalNormGenerator_spec (i : ℕ) :
    L.IsNormGenerator (L.pairingLattice π i) (L.canonicalNormGenerator π hπ i) :=
  Classical.choose_spec (L.pairingLattice_exists_represented_normGenerator π hπ i)

theorem canonicalNormGenerator_ne_zero (i : ℕ) : L.canonicalNormGenerator π hπ i ≠ 0 :=
  (L.canonicalNormGenerator_spec π hπ i).ne_zero L _
    (L.pairingLattice_normIdeal_ne_bot hπ.ne_zero i)

theorem canonicalNormGenerator_valuation (i : ℕ) :
    IsDiscreteValuationRing.addVal A (L.canonicalNormGenerator π hπ i) =
      (L.canonicalNormExponent π hπ i : ℕ∞) := by
  rw [L.canonicalNormExponent_spec]
  exact (L.canonicalNormGenerator_spec π hπ i).valuation L _ π hπ

theorem canonicalNormExponent_lower_bound (i : ℕ) : i ≤ L.canonicalNormExponent π hπ i := by
  have h := le_trans (L.pairingLattice_scaleExponent_bound π hπ i)
    (L.scaleExponent_le_normExponent (L.pairingLattice π i) π hπ)
  rw [← L.canonicalNormExponent_spec] at h
  exact_mod_cast h

theorem canonicalNormExponent_le_weightExponent (i : ℕ) :
    L.canonicalNormExponent π hπ i ≤ L.canonicalWeightExponent π hπ i := by
  have h := L.normExponent_le_weightExponent (L.pairingLattice π i) π hπ
  rw [← L.canonicalNormExponent_spec, ← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2] (D : LocalDensityMass.DyadicBase A κ)

/-- The norm/weight gap is bounded by e, without assuming a Jordan scale. -/
theorem canonicalWeightExponent_bound (i : ℕ) :
    L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible i ≤
      D.ramificationIndex + L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible i := by
  have h := le_trans (L.weightExponent_bound (L.pairingLattice D.uniformizer i) D)
    (add_le_add le_rfl (L.scaleExponent_le_normExponent
      (L.pairingLattice D.uniformizer i) D.uniformizer D.uniformizer_irreducible))
  rw [← L.canonicalNormExponent_spec, ← L.canonicalWeightExponent_spec] at h
  exact_mod_cast h

end LocalDensityMass.BasedLattice
