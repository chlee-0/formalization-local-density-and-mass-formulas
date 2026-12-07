import LocalDensityMass.Lattice.GramIndex
import LocalDensityMass.Foundations.GroupSchemes.SymmetricIndex
import LocalDensityMass.Geometry.Smoothening.DeltaLieDeterminantValue
import Mathlib.Tactic.Linarith

noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (LinearMap.range (VolumeMatrices.symMap A n)) :=
  Module.addCommMonoidToAddCommGroup A

/-- The Ttilde chart proves finiteness of its full matrix quotient length. -/
theorem stableQuotient_length_ne_top :
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalStableMatrixMap D))≠⊤ := by
  classical
  let bT : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A (L.stableEnd D) :=
    L.smoothStageBasis (L.stabilizationIndex D)
  let bM := Module.finBasis A (Matrix (Fin n) (Fin n) A)
  have h := VolumeMatrices.smith_length_det bT bM
    (L.physicalStableMatrixMap D)
    (L.smoothStageMatrixMap_injective (L.stabilizationIndex D))
  rw [h.1]
  exact fun ht => h.2 (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)

/-- The Htilde chart proves finiteness inside the entire symmetric module. -/
theorem htildeQuotient_length_ne_top :
    Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸ LinearMap.range (L.stableFormsMatrixMap D))≠⊤ := by
  classical
  letI : Module.Finite A (VolumeMatrices.symmetricLattice A n) := Module.Finite.of_injective
    (VolumeMatrices.symmetricLattice A n).subtype Subtype.val_injective
  letI : Module.Free A (VolumeMatrices.symmetricLattice A n) :=
    Module.free_of_finite_type_torsion_free' (R:=A) (M:=↥(VolumeMatrices.symmetricLattice A n))
  let bH := L.stableFormsBasis D
  let bS := Module.finBasis A (VolumeMatrices.symmetricLattice A n)
  have h := VolumeMatrices.smith_length_det bH bS
    (L.stableFormsMatrixMap D) (L.stableFormsMatrixMap_injective D)
  rw [h.1]
  exact fun ht => h.2 (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)

/-- Signed lattice difference of the same modules, with finite lengths proved internally. -/
def physicalLatticeExponent : ℤ :=
  ((WithTop.untop
    (Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸
      LinearMap.range (L.stableFormsMatrixMap D)))
    (L.htildeQuotient_length_ne_top D) : ℕ) : ℤ)-
  ((WithTop.untop
    (Module.length A ((Matrix (Fin n) (Fin n) A) ⧸
      LinearMap.range (L.physicalStableMatrixMap D)))
    (L.stableQuotient_length_ne_top D) : ℕ) : ℤ)
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The alternating quotient has finite length, including the empty rank-one frame. -/
theorem altQuotient_length_ne_top :
    Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
      LinearMap.range (L.deltaLieMap D)) ≠ ⊤ := by
  rw [L.deltaLieCoordinateMatrix_length D]
  exact fun ht => L.deltaLieCoordinateMatrix_det_ne_zero D
    (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)

/-- Both exact sequences give the whole integral length balance before subtraction. -/
theorem physicalLengths_balance :
    Module.length A ((VolumeMatrices.symmetricLattice A n) ⧸
      LinearMap.range (L.stableFormsMatrixMap D)) +
    Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
      LinearMap.range (L.deltaLieMap D)) =
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸
      LinearMap.range (L.physicalStableMatrixMap D)) +
      n • IsDiscreteValuationRing.addVal A L.gram.det +
      ((n * D.ramificationIndex : ℕ) : ℕ∞) := by
  rw [L.symImageQuotient_length D]
  calc
    _ = (Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
          LinearMap.range (L.deltaLieMap D)) +
        Module.length A ((LinearMap.range (VolumeMatrices.symMap A n)) ⧸
          L.physicalHtildeInSymRange D)) +
        ((n * D.ramificationIndex : ℕ) : ℕ∞) := by ac_rfl
    _ = _ := by
      rw [←L.physicalQuotient_length D,L.gramShiftQuotient_length_value D]

/-- The difference of the two finite lattice lengths equals the signed determinant exponent. -/
theorem physicalLatticeExponent_value :
    L.physicalLatticeExponent D =
      (n : ℤ) * (D.ramificationIndex : ℤ) +
      WithTop.untop
        (DVR.value D.uniformizer D.uniformizer_irreducible
          (L.gram.map (algebraMap A F)).det)
        (by exact fun ht => L.generic_det_ne_zero ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)) -
      WithTop.untop
        (DVR.value D.uniformizer D.uniformizer_irreducible (L.jlFrame D).det)
        (by exact fun ht => L.jlFrame_det_ne_zero D ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)) := by
  let ha := L.stableQuotient_length_ne_top D
  let hb := L.htildeQuotient_length_ne_top D
  let hc := L.altQuotient_length_ne_top D
  have hg : IsDiscreteValuationRing.addVal A L.gram.det ≠ ⊤ :=
    fun ht => L.initialEnd_gramBound.1
      (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
  let a := WithTop.untop _ ha
  let b := WithTop.untop _ hb
  let c := WithTop.untop _ hc
  let g := WithTop.untop _ hg
  have hbalance := L.physicalLengths_balance D
  rw [←WithTop.coe_untop _ hb,←WithTop.coe_untop _ hc,
    ←WithTop.coe_untop _ ha,←WithTop.coe_untop _ hg] at hbalance
  have hnat : b + c = a + n * g + n * D.ramificationIndex := by
    have h : b + c = a + n • g + n * D.ramificationIndex := WithTop.coe_inj.mp hbalance
    simpa only [nsmul_eq_mul,Nat.cast_id] using h
  have hGram : DVR.value D.uniformizer D.uniformizer_irreducible
      (L.gram.map (algebraMap A F)).det = ((g : ℤ) : WithTop ℤ) := by
    have hdet := (algebraMap A F).map_det L.gram
    simp only [RingHom.mapMatrix_apply] at hdet
    rw [←hdet,DVR.value_algebraMap,←WithTop.coe_untop _ hg]
    rfl
  let hj : DVR.value D.uniformizer D.uniformizer_irreducible
      (L.jlFrame D).det ≠ ⊤ :=
    by exact fun ht => L.jlFrame_det_ne_zero D ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)
  let j := WithTop.untop _ hj
  have hAlt := L.deltaLieQuotient_length_value D
  rw [←WithTop.coe_untop _ hc,hGram,←WithTop.coe_untop _ hj] at hAlt
  change ((c : ℤ) : WithTop ℤ) = (j : WithTop ℤ) +
    (n - 1) • ((g : ℤ) : WithTop ℤ) at hAlt
  have hci : (c : ℤ) = j + ((n - 1 : ℕ) : ℤ) * (g : ℤ) := by
    have h : (c : ℤ) = j + (n - 1) • (g : ℤ) := WithTop.coe_inj.mp hAlt
    simpa only [nsmul_eq_mul] using h
  have hbi : (b : ℤ) + (c : ℤ) =
      (a : ℤ) + (n : ℤ) * (g : ℤ) + (n : ℤ) * (D.ramificationIndex : ℤ) := by
    exact_mod_cast hnat
  have hn : (n : ℤ) = ((n - 1 : ℕ) : ℤ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel L.rank_pos).symm
  have hGramInt : WithTop.untop
      (DVR.value D.uniformizer D.uniformizer_irreducible
        (L.gram.map (algebraMap A F)).det)
      (by exact fun ht => L.generic_det_ne_zero ((DVR.value_eq_top_iff D.uniformizer D.uniformizer_irreducible _).mp ht)) = (g : ℤ) := by
    simp only [hGram,WithTop.untop_coe]
  rw [hGramInt]
  change (b : ℤ) - (a : ℤ) =
    (n : ℤ) * (D.ramificationIndex : ℤ) + (g : ℤ) - j
  nlinarith [hci,hbi,congrArg (fun k : ℤ => k * (g : ℤ)) hn]
end LocalDensityMass.BasedLattice
