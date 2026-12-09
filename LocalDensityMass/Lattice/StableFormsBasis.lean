import LocalDensityMass.Foundations.Representations.Stabilization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Finite free chart of same Htilde, not H0 or Hprime substituted for it. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Gram lower lattice of the initial dual-integral form module. -/
def initialFormsMatrixLower :
    VolumeMatrices.symmetricLattice A n →ₗ[A] L.initialForms :=
  (L.gram.det • (LinearMap.id : VolumeMatrices.symmetricLattice A n →ₗ[A]
    VolumeMatrices.symmetricLattice A n)).codRestrict L.initialForms (by
      intro C
      refine ⟨C.val*L.gram.adjugate,?_⟩
      change L.gram.det • C.val=(C.val*L.gram.adjugate)*L.gram
      rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,mul_one])

/-- Same H0 has an internal psi preimage after multiplication by two. -/
theorem initialForms_two_mem_psi (C : L.initialForms) :
    (2:A) • C ∈ LinearMap.range L.initialPsi := by
  obtain ⟨Z,hZ⟩ := C.property
  have hZt : L.gram*Z.transpose=C.val.val := by
    have ht := congrArg Matrix.transpose hZ
    simpa only [Matrix.transpose_mul,L.gram_symmetric.eq,C.val.property.eq] using ht.symm
  let X : L.initialEnd := ⟨Z.transpose,⟨Z,hZt.trans hZ⟩⟩
  refine ⟨X,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change L.gram*Z.transpose+Z.transpose.transpose*L.gram=(2:A) • C.val.val
  rw [hZt,Matrix.transpose_transpose,← hZ]
  simp only [two_smul]

variable [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- Whole lower lattice 4H0 lies in the entire stabilized psi image. -/
theorem stableForms_four_mem (C : L.initialForms) :
    (4:A) • C ∈ L.stableForms D := by
  obtain ⟨X,hX⟩ := L.initialForms_two_mem_psi C
  refine ⟨(2:A) • X,L.smoothStage_two_mem (L.stabilizationIndex D) X,?_⟩
  rw [map_smul,hX,smul_smul]
  norm_num

/-- Inclusion into full symmetric Hprime, without collapsing Htilde to it. -/
def stableFormsMatrixMap : L.stableForms D →ₗ[A]
    VolumeMatrices.symmetricLattice A n :=
  L.initialForms.subtype.comp (L.stableForms D).subtype

/-- OWN 4detH lower map from full symmetric matrices into Htilde. -/
def stableFormsMatrixLower : VolumeMatrices.symmetricLattice A n →ₗ[A]
    L.stableForms D :=
  ((4:A) • L.initialFormsMatrixLower).codRestrict (L.stableForms D)
    (fun C => L.stableForms_four_mem D (L.initialFormsMatrixLower C))

theorem stableFormsMatrixMap_injective :
    Function.Injective (L.stableFormsMatrixMap D) := by
  intro C E h
  apply Subtype.ext
  apply Subtype.ext
  exact h

theorem stableFormsMatrixLower_matrix (C : VolumeMatrices.symmetricLattice A n) :
    L.stableFormsMatrixMap D (L.stableFormsMatrixLower D C)=
      ((4:A)*L.gram.det) • C := by
  change (4:A) • (L.gram.det • C)=_
  rw [smul_smul]

theorem stableFormsMatrixLower_injective :
    Function.Injective (L.stableFormsMatrixLower D) := by
  intro C E h
  have he := congrArg (L.stableFormsMatrixMap D) h
  rw [L.stableFormsMatrixLower_matrix,L.stableFormsMatrixLower_matrix] at he
  have hc : (4:A)*L.gram.det≠0 := mul_ne_zero (by norm_num) L.initialEnd_gramBound.1
  apply Subtype.ext
  ext i j
  have hij := congrFun (congrFun (congrArg Subtype.val he) i) j
  change ((4:A)*L.gram.det)*C.val i j=((4:A)*L.gram.det)*E.val i j at hij
  exact mul_left_cancel₀ hc hij

private theorem choStableForms_finite : Module.Finite A (L.stableForms D) := by
  letI : IsNoetherian A (L.stableForms D) :=
    isNoetherian_of_injective
      ((VolumeMatrices.symmetricLattice A n).subtype.comp (L.stableFormsMatrixMap D))
      (Subtype.coe_injective.comp (L.stableFormsMatrixMap_injective D))
  infer_instance

/-- Both injections prove full symmetric rank for Htilde, without a caller certificate. -/
theorem stableForms_finrank :
    Module.finrank A (L.stableForms D)=
      Module.finrank A (VolumeMatrices.symmetricLattice A n) := by
  letI : Module.Finite A (L.stableForms D) := choStableForms_finite L D
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (L.stableFormsMatrixMap_injective D))
    (LinearMap.finrank_le_finrank_of_injective (L.stableFormsMatrixLower_injective D))

/-- Finite free Htilde chart with the same symmetric-rank index, not a supplied frame. -/
def stableFormsBasis :
    Module.Basis (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) A
      (L.stableForms D) := by
  letI : AddCommGroup (L.stableForms D) :=
    Module.addCommMonoidToAddCommGroup A
  letI : Module.Finite A (L.stableForms D) := choStableForms_finite L D
  letI : Module.Free A (L.stableForms D) := Module.free_of_finite_type_torsion_free' (R:=A) (M:=↥(L.stableForms D))
  exact (Module.finBasis A (L.stableForms D)).reindex (finCongr (L.stableForms_finrank D))
end LocalDensityMass.BasedLattice
