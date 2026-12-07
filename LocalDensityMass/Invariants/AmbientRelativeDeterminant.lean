import LocalDensityMass.Foundations.GroupSchemes.AmbientCovolume
import LocalDensityMass.Invariants.RelativeDeterminant

/-! Comparison of the ambient determinant pullback with the integral
split determinant. The comparison coefficient includes a unit, so the
signed covolume valuation is preserved. -/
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
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (VolumeMatrices.symmetricLattice A n)

private def ambientRelativeIndex :
    Fin (Module.finrank A (Matrix (Fin n) (Fin n) A)) ≃ (Fin d ⊕ Fin h) := by
  let bT : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) :=
    L.smoothStageBasis (L.stabilizationIndex D)
  exact bT.indexEquiv (L.cotangentSplitBasis D m hm)

/-- The ambient determinant pulled back along the inclusion of T, using
the same reindexing of ambient and stage coordinates as in the split
determinant. -/
def ambientRelativePullback :
    L.stableEnd D [⋀^Fin d ⊕ Fin h]→ₗ[A] A := by
  letI : AddCommMonoid (Matrix (Fin n) (Fin n) A) :=
    (inferInstance : AddCommGroup (Matrix (Fin n) (Fin n) A)).toAddCommMonoid
  exact ((L.ambientMatrixBasis).reindex
    (ambientRelativeIndex L D m hm)).det.compLinearMap (L.physicalStableMatrixMap D)

set_option maxHeartbeats 800000 in
private theorem ambientRelative_stage :
    L.ambientRelativePullback D m hm (L.relativeStageBasis D m hm) =
      (L.ambientStageMatrix D).det := by
  letI : AddCommMonoid (L.stableEnd D) :=
    (inferInstance : AddCommGroup (L.stableEnd D)).toAddCommMonoid
  letI : AddCommMonoid (Matrix (Fin n) (Fin n) A) :=
    (inferInstance : AddCommGroup (Matrix (Fin n) (Fin n) A)).toAddCommMonoid
  let bT : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) :=
    L.smoothStageBasis (L.stabilizationIndex D)
  let bM := L.ambientMatrixBasis
  let e := bT.indexEquiv (L.cotangentSplitBasis D m hm)
  change (bM.reindex e).det
    (fun i => L.physicalStableMatrixMap D ((bT.reindex e) i)) = _
  rw [Module.Basis.det_reindex]
  have hfam : (fun i => L.physicalStableMatrixMap D ((bT.reindex e) i)) ∘ e =
      fun i => L.physicalStableMatrixMap D (bT i) := by
    funext i
    simp only [Function.comp_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [hfam]
  change (bM.toMatrix (fun i => L.physicalStableMatrixMap D (bT i))).det = _
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, ambientStageMatrix, LinearMap.toMatrix_apply]
  exact (LinearMap.toMatrix_apply bT bM (L.physicalStableMatrixMap D) i j).symm

/-- The exact ambient inclusion determinant is the pullback coefficient.
Simultaneous reindexing adds no undisclosed sign. -/
theorem ambientRelativeDeterminant_ambient :
    L.ambientRelativePullback D m hm =
      (L.ambientStageMatrix D).det • (L.relativeStageBasis D m hm).det := by
  rw [← ambientRelative_stage L D m hm]
  exact (L.ambientRelativePullback D m hm).eq_smul_basis_det
    (L.relativeStageBasis D m hm)

/-- The comparison coefficient includes the unit from the determinant factorization. -/
def ambientRelativeScalar : F :=
  L.ambientCovolumeScalar D *
    algebraMap A F
      (L.relativeDeterminant D m hm (L.relativeStageBasis D m hm))

/-- The same Htilde ambient determinant times the relative form is this scalar
times the full ambient determinant pullback, at every integral family. -/
theorem ambientRelativeDeterminant_comparison
    (X : (Fin d ⊕ Fin h) → L.stableEnd D) :
    algebraMap A F (L.ambientFormsMatrix D).det *
        algebraMap A F (L.relativeDeterminant D m hm X) =
      L.ambientRelativeScalar D m hm *
        algebraMap A F (L.ambientRelativePullback D m hm X) := by
  have hp := congrArg (fun q : L.stableEnd D [⋀^Fin d ⊕ Fin h]→ₗ[A] A => q X)
    (L.ambientRelativeDeterminant_ambient D m hm)
  have hr := congrArg (fun q : L.stableEnd D [⋀^Fin d ⊕ Fin h]→ₗ[A] A => q X)
    (L.relativeDeterminant_stage_comparison D m hm)
  change L.ambientRelativePullback D m hm X =
    (L.ambientStageMatrix D).det * (L.relativeStageBasis D m hm).det X at hp
  change L.relativeDeterminant D m hm X =
    L.relativeDeterminant D m hm (L.relativeStageBasis D m hm) *
      (L.relativeStageBasis D m hm).det X at hr
  have ht : algebraMap A F (L.ambientStageMatrix D).det ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective A F).ne (L.ambientCovolume_inclusions D).1.2
  rw [hr, hp, map_mul, map_mul]
  change _ = ((algebraMap A F (L.ambientFormsMatrix D).det /
      algebraMap A F (L.ambientStageMatrix D).det) *
      algebraMap A F (L.relativeDeterminant D m hm (L.relativeStageBasis D m hm))) * _
  conv_lhs =>
    rw [← div_mul_cancel₀ (algebraMap A F (L.ambientFormsMatrix D).det) ht]
  ac_rfl

/-- The unit in the determinant factorization preserves the signed covolume valuation. -/
theorem ambientRelativeDeterminant_value :
    L.ambientRelativeScalar D m hm ≠ 0 ∧
      DVR.value D.uniformizer D.uniformizer_irreducible
        (L.ambientRelativeScalar D m hm) =
        (L.physicalLatticeExponent D : WithTop ℤ) := by
  let c := L.relativeDeterminant D m hm (L.relativeStageBasis D m hm)
  have hc : IsUnit c := L.relativeDeterminant_stage_unit D m hm
  have hcf : algebraMap A F c ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A F).ne hc.ne_zero
  refine ⟨mul_ne_zero (L.ambientCovolume_ne_zero D) hcf, ?_⟩
  have hcv : DVR.value D.uniformizer D.uniformizer_irreducible (algebraMap A F c) = 0 := by
    rw [DVR.value_algebraMap, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hc]
    rfl
  change DVR.value D.uniformizer D.uniformizer_irreducible
    (L.ambientCovolumeScalar D * algebraMap A F c) = _
  rw [DVR.value_mul, L.ambientCovolume_value D, hcv, add_zero]

end LocalDensityMass.BasedLattice
