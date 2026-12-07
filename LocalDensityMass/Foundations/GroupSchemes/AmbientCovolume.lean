import LocalDensityMass.Manuscript.Section06.PhysicalLatticeLength

/-! Ambient inclusion determinants for the same Ttilde and Htilde.
Their field ratio has the signed lattice-index exponent. This does not
identify that ratio with a physical invariant-form or Cho/BLR measure scalar. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- One fixed ambient matrix basis, shared by the matrix and Smith application. -/
def ambientMatrixBasis (lattice : BasedLattice A F n) :
    Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (Matrix (Fin n) (Fin n) A) :=
  Module.finBasis A (Matrix (Fin n) (Fin n) A)

/-- Full symmetric ambient basis. No caller freeness or basis certificate. -/
def ambientSymmetricBasis (lattice : BasedLattice A F n) :
    Module.Basis (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) A
      (VolumeMatrices.symmetricLattice A n) := by
  letI : Module.Finite A (VolumeMatrices.symmetricLattice A n) := Module.Finite.of_injective
    (VolumeMatrices.symmetricLattice A n).subtype Subtype.val_injective
  letI : Module.Free A (VolumeMatrices.symmetricLattice A n) :=
    Module.free_of_finite_type_torsion_free' (R := A)
      (M := ↥(VolumeMatrices.symmetricLattice A n))
  exact Module.finBasis A (VolumeMatrices.symmetricLattice A n)

/-- The stable T inclusion in the entire matrix ambient module. -/
def ambientStageMatrix :
    Matrix (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)))
      (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A := by
  letI : AddCommMonoid (L.stableEnd D) :=
    (inferInstance : AddCommGroup (L.stableEnd D)).toAddCommMonoid
  letI : AddCommMonoid (Matrix (Fin n) (Fin n) A) :=
    (inferInstance : AddCommGroup (Matrix (Fin n) (Fin n) A)).toAddCommMonoid
  let bT : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) :=
    L.smoothStageBasis (L.stabilizationIndex D)
  exact LinearMap.toMatrix bT
    L.ambientMatrixBasis (L.physicalStableMatrixMap D)

/-- The Htilde inclusion in the entire symmetric ambient module. -/
def ambientFormsMatrix :
    Matrix (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n)))
      (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) A := by
  letI : AddCommMonoid (L.stableForms D) :=
    (inferInstance : AddCommGroup (L.stableForms D)).toAddCommMonoid
  letI : AddCommMonoid (VolumeMatrices.symmetricLattice A n) :=
    (inferInstance : AddCommGroup (VolumeMatrices.symmetricLattice A n)).toAddCommMonoid
  exact LinearMap.toMatrix (L.stableFormsBasis D) (L.ambientSymmetricBasis)
    (L.stableFormsMatrixMap D)

set_option pp.all true in
set_option maxHeartbeats 800000 in
/-- Both full quotient lengths equal their inclusion determinant valuations. -/
theorem ambientCovolume_inclusions :
    (Module.length A ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.physicalStableMatrixMap D)) =
      IsDiscreteValuationRing.addVal A (L.ambientStageMatrix D).det ∧
      (L.ambientStageMatrix D).det ≠ 0) ∧
    (Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸
        LinearMap.range (L.stableFormsMatrixMap D)) =
      IsDiscreteValuationRing.addVal A (L.ambientFormsMatrix D).det ∧
      (L.ambientFormsMatrix D).det ≠ 0) := by
  let bT : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) :=
    L.smoothStageBasis (L.stabilizationIndex D)
  have hT := VolumeMatrices.smith_length_det
      bT
      (L.ambientMatrixBasis) (L.physicalStableMatrixMap D)
      (L.smoothStageMatrixMap_injective (L.stabilizationIndex D))
  have hH := VolumeMatrices.smith_length_det (L.stableFormsBasis D)
      (L.ambientSymmetricBasis) (L.stableFormsMatrixMap D)
      (L.stableFormsMatrixMap_injective D)
  simpa only [ambientStageMatrix, ambientFormsMatrix] using And.intro hT hH

/-- The ratio of the same two ambient inclusion determinants, inside the F. -/
def ambientCovolumeScalar : F :=
  algebraMap A F (L.ambientFormsMatrix D).det /
    algebraMap A F (L.ambientStageMatrix D).det

/-- Injectivity of the two full inclusions proves the ratio is nonzero. -/
theorem ambientCovolume_ne_zero : L.ambientCovolumeScalar D ≠ 0 := by
  apply div_ne_zero
  · simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.ambientCovolume_inclusions D).2.2
  · simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.ambientCovolume_inclusions D).1.2

/-- The ratio has the same signed length difference, with no natural subtraction. -/
theorem ambientCovolume_value :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (L.ambientCovolumeScalar D) =
      (L.physicalLatticeExponent D : WithTop ℤ) := by
  let ha := L.stableQuotient_length_ne_top D
  let hb := L.htildeQuotient_length_ne_top D
  let a := WithTop.untop _ ha
  let b := WithTop.untop _ hb
  let hc : DVR.value D.uniformizer D.uniformizer_irreducible
      (L.ambientCovolumeScalar D) ≠ ⊤ := by
    exact fun ht => L.ambientCovolume_ne_zero D
      ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)
  let c := WithTop.untop _ hc
  have hT : DVR.value D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (L.ambientStageMatrix D).det) = ((a : ℤ) : WithTop ℤ) := by
    rw [DVR.value_algebraMap, ← (L.ambientCovolume_inclusions D).1.1,
      ← WithTop.coe_untop _ ha]
    rfl
  have hH : DVR.value D.uniformizer D.uniformizer_irreducible
      (algebraMap A F (L.ambientFormsMatrix D).det) = ((b : ℤ) : WithTop ℤ) := by
    rw [DVR.value_algebraMap, ← (L.ambientCovolume_inclusions D).2.1,
      ← WithTop.coe_untop _ hb]
    rfl
  have hden : algebraMap A F (L.ambientStageMatrix D).det ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.ambientCovolume_inclusions D).1.2
  have hprod : L.ambientCovolumeScalar D *
      algebraMap A F (L.ambientStageMatrix D).det =
      algebraMap A F (L.ambientFormsMatrix D).det :=
    div_mul_cancel₀ _ hden
  have hv := congrArg (DVR.value D.uniformizer D.uniformizer_irreducible) hprod
  rw [DVR.value_mul, hT, hH, ← WithTop.coe_untop _ hc] at hv
  have hi : c + (a : ℤ) = (b : ℤ) := WithTop.coe_inj.mp hv
  rw [← WithTop.coe_untop _ hc]
  change (c : WithTop ℤ) = (((b : ℤ) - (a : ℤ) : ℤ) : WithTop ℤ)
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (eq_sub_of_add_eq hi)

end LocalDensityMass.BasedLattice
