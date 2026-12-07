import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength
import LocalDensityMass.Foundations.FiniteGroups.FiniteLengthCard

/-! Quotient cardinality ratio for Cho's integer lattice exponent. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

include D in
/-- Restricted object comparison: a nonzero lower scalar constructs a finite quotient. -/
private theorem choQuotientFinite {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (S : Submodule A M) (c : A) (hc : c ≠ 0)
    (hS : ∀ x : M, c • x ∈ S) : Finite (M ⧸ S) := by
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc D.uniformizer_irreducible
  have hp (x : M) : D.uniformizer ^ k • x ∈ S := by
    have hu' : c * (↑u⁻¹ : A) = D.uniformizer ^ k := by
      rw [hu]
      calc
        ((u : A) * D.uniformizer ^ k) * (↑u⁻¹ : A) =
          ((u : A) * (↑u⁻¹ : A)) * D.uniformizer ^ k := by ring
        _ = D.uniformizer ^ k := by simp
    simpa only [smul_smul,hu'] using hS ((↑u⁻¹ : A) • x)
  let R := CongruenceRing D.uniformizer k
  let ρ : A →+* R := Ideal.Quotient.mk (Ideal.span {D.uniformizer ^ k})
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker ρ = Ideal.span {D.uniformizer ^ k} := Ideal.mk_ker
  letI : Finite R := D.quotient_finite k
  letI := ResidueScalars.module ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (D.uniformizer ^ k) hk S hp)
  letI := ResidueScalars.finiteModule ρ hρ
    (ResidueScalars.quotient_kernel_annihilates ρ (D.uniformizer ^ k) hk S hp)
  exact Module.finite_of_finite R

/-- Lower T map makes the whole matrix quotient a finite set. -/
theorem stableQuotient_finite :
    Finite ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D)) := by
  apply choQuotientFinite D _ ((2 : A) * L.gram.det)
    (mul_ne_zero two_ne_zero L.initialEnd_gramBound.1)
  intro X
  exact ⟨L.smoothStageMatrixLower (L.stabilizationIndex D) X,
    L.smoothStageMatrixLower_matrix (L.stabilizationIndex D) X⟩

/-- Lower Htilde map makes the whole symmetric quotient finite. -/
theorem htildeQuotient_finite :
    Finite ((VolumeMatrices.symmetricLattice A n) ⧸
      LinearMap.range (L.stableFormsMatrixMap D)) := by
  letI : Module.Finite A (VolumeMatrices.symmetricLattice A n) :=
    Module.Finite.of_injective (VolumeMatrices.symmetricLattice A n).subtype Subtype.val_injective
  apply choQuotientFinite D _ ((4 : A) * L.gram.det)
    (mul_ne_zero (by norm_num) L.initialEnd_gramBound.1)
  intro C
  exact ⟨L.stableFormsMatrixLower D C,L.stableFormsMatrixLower_matrix D C⟩

/-- Cardinality of the Mat/T quotient with its internally finite length. -/
theorem stableQuotient_card :
    Nat.card ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D)) =
      Nat.card κ ^ WithTop.untop
        (Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D)))
        (L.stableQuotient_length_ne_top D) := by
  letI := L.stableQuotient_finite D
  have h := LocalDensityMass.card_eq_card_residue_pow_length D
    ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D))
  rw [←WithTop.coe_untop _ (L.stableQuotient_length_ne_top D)] at h
  exact h

/-- Cardinality of the whole Sym/Htilde quotient. -/
theorem htildeQuotient_card :
    Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D)) =
      Nat.card κ ^ WithTop.untop
        (Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D)))
        (L.htildeQuotient_length_ne_top D) := by
  letI := L.htildeQuotient_finite D
  have h := LocalDensityMass.card_eq_card_residue_pow_length D
    ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D))
  rw [←WithTop.coe_untop _ (L.htildeQuotient_length_ne_top D)] at h
  exact h

/-- The ratio of the two quotient cardinalities in Cho’s normalization is q raised to
the signed difference of lattice lengths. -/
theorem physicalIndex_card_ratio :
    (Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
      LinearMap.range (L.stableFormsMatrixMap D)) : ℚ) /
    (Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
      LinearMap.range (L.physicalStableMatrixMap D)) : ℚ) =
      (Nat.card κ : ℚ) ^ (L.physicalLatticeExponent D) := by
  have hq : (Nat.card κ : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [L.stableQuotient_card D,L.htildeQuotient_card D,
    physicalLatticeExponent,zpow_sub₀ hq]
  simp only [zpow_natCast,Nat.cast_pow]

/-- The defining quotient ratio determines its integer exponent uniquely. -/
theorem physicalIndex_exponent_unique (N : ℤ)
    (hN : (Nat.card κ : ℚ) ^ N =
      (Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
        LinearMap.range (L.stableFormsMatrixMap D)) : ℚ) /
      (Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.physicalStableMatrixMap D)) : ℚ)) :
    N = L.physicalLatticeExponent D := by
  have hqNat : 1 < Nat.card κ := by
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card : 1 < Fintype.card κ)
  have hq : (1 : ℚ) < (Nat.card κ : ℚ) := by exact_mod_cast hqNat
  exact (zpow_right_strictMono₀ hq).injective (hN.trans (L.physicalIndex_card_ratio D))

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- In `prop:N-volume-comparison`, the exponent N defined by the ratio of Cho’s
quotient cardinalities equals the determinant exponent. -/
theorem physicalIndex_n_value (N : ℤ)
    (hN : (Nat.card κ : ℚ) ^ N =
      (Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
        LinearMap.range (L.stableFormsMatrixMap D)) : ℚ) /
      (Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.physicalStableMatrixMap D)) : ℚ)) :
    N = (n : ℤ) * (D.ramificationIndex : ℤ) +
      WithTop.untop
        (DVR.value D.uniformizer D.uniformizer_irreducible
          (L.gram.map (algebraMap A F)).det)
        (by exact fun ht => L.generic_det_ne_zero ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)) -
      WithTop.untop
        (DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det)
        (by exact fun ht => L.jlFrame_det_ne_zero D ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)) :=
  (L.physicalIndex_exponent_unique D N hN).trans (L.physicalLatticeExponent_value D)
end LocalDensityMass.BasedLattice
