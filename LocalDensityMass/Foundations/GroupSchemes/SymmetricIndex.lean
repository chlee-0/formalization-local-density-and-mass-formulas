import LocalDensityMass.LocalDensity.Dyadic.PhysicalIntersection

/-! Same whole symmetric quotient and symmetrization cokernel. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (LinearMap.range (VolumeMatrices.symMap A n)) :=
  Module.addCommMonoidToAddCommGroup A

/-- Entire Htilde lies in the integral sym image. -/
theorem physicalHtilde_le_symRange :
    LinearMap.range (L.stableFormsMatrixMap D) ≤
      LinearMap.range (VolumeMatrices.symMap A n) := by
  rw [←L.physicalDeltaStableMap_sym_range D]
  rintro C ⟨X,hX,rfl⟩
  exact ⟨X,rfl⟩

/-- Inclusion induces the whole symmetric quotient map. -/
def symImageQuotientMap :
    ((LinearMap.range (VolumeMatrices.symMap A n)) ⧸ L.physicalHtildeInSymRange D) →ₗ[A]
      ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D)) :=
  (L.physicalHtildeInSymRange D).mapQ
    (LinearMap.range (L.stableFormsMatrixMap D))
    (LinearMap.range (VolumeMatrices.symMap A n)).subtype (by intro C hC;exact hC)

/-- Every full symmetric representative is unchanged. -/
theorem symImageQuotientMap_mk (C : LinearMap.range (VolumeMatrices.symMap A n)) :
    L.symImageQuotientMap D (Submodule.Quotient.mk C)=Submodule.Quotient.mk C.val := rfl

/-- Htilde preimage supplies injection of the quotient. -/
theorem symImageQuotientMap_injective :
    Function.Injective (L.symImageQuotientMap D) := by
  rw [←LinearMap.ker_eq_bot]
  apply le_antisymm
  · intro q hq
    obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective (L.physicalHtildeInSymRange D) q
    change (Submodule.Quotient.mk C.val :
      (VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D))=0 at hq
    have hmem : C.val ∈ LinearMap.range (L.stableFormsMatrixMap D) :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range (L.stableFormsMatrixMap D))).mp hq
    exact (Submodule.Quotient.mk_eq_zero (L.physicalHtildeInSymRange D)).mpr hmem
  · exact bot_le

/-- Projection to the whole symmetrization cokernel. -/
def symCokernelProjection :
    ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D)) →ₗ[A]
      ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (VolumeMatrices.symMap A n)) :=
  (LinearMap.range (L.stableFormsMatrixMap D)).mapQ
    (LinearMap.range (VolumeMatrices.symMap A n)) LinearMap.id
    (L.physicalHtilde_le_symRange D)

/-- Every full symmetric matrix class keeps the same representative. -/
theorem symCokernelProjection_mk (C : VolumeMatrices.symmetricLattice A n) :
    L.symCokernelProjection D (Submodule.Quotient.mk C)=Submodule.Quotient.mk C := rfl

/-- The source representatives prove surjectivity internally. -/
theorem symCokernelProjection_surjective :
    Function.Surjective (L.symCokernelProjection D) := by
  intro q
  obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (VolumeMatrices.symMap A n)) q
  exact ⟨Submodule.Quotient.mk C,rfl⟩

/-- The whole Htilde and sym quotients form the source exact sequence. -/
theorem symImageQuotient_exact :
    Function.Exact (L.symImageQuotientMap D) (L.symCokernelProjection D) := by
  apply LinearMap.exact_iff.mpr
  symm
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective (L.physicalHtildeInSymRange D) a
    change (Submodule.Quotient.mk C.val :
      (VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (VolumeMatrices.symMap A n))=0
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (VolumeMatrices.symMap A n))).mpr C.property
  · intro hq
    obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (L.stableFormsMatrixMap D)) q
    change (Submodule.Quotient.mk C :
      (VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (VolumeMatrices.symMap A n))=0 at hq
    let V : LinearMap.range (VolumeMatrices.symMap A n) :=
      ⟨C,(Submodule.Quotient.mk_eq_zero (LinearMap.range (VolumeMatrices.symMap A n))).mp hq⟩
    exact ⟨Submodule.Quotient.mk V,rfl⟩

/-- The entire symmetric quotient has the n*e cokernel correction. -/
theorem symImageQuotient_length :
    Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D))=
      Module.length A ((LinearMap.range (VolumeMatrices.symMap A n)) ⧸ L.physicalHtildeInSymRange D)+
        ((n*D.ramificationIndex : ℕ) : ℕ∞) := by
  rw [←VolumeMatrices.symCokernel_length A n D]
  exact Module.length_eq_add_of_exact (L.symImageQuotientMap D)
    (L.symCokernelProjection D) (L.symImageQuotientMap_injective D)
    (L.symCokernelProjection_surjective D) (L.symImageQuotient_exact D)
end LocalDensityMass.BasedLattice
