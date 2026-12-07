import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelCotangent
import LocalDensityMass.Geometry.Smoothening.DeltaLieMap
import Mathlib.RingTheory.Length

/-! The same full Gram image and whole alternating intersection. -/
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

/-- Stabilized A-lattice inside Mat_n(A). -/
def physicalStableMatrixMap : L.stableEnd D →ₗ[A] Matrix (Fin n) (Fin n) A :=
  L.smoothStageMatrixMap (L.stabilizationIndex D)

/-- Left multiplication by h-Gram, with no inverse Gram. -/
def physicalDeltaStableMap : L.stableEnd D →ₗ[A] Matrix (Fin n) (Fin n) A :=
  L.gramLeftMap.comp (L.physicalStableMatrixMap D)

/-- Whole sym(delta X) is same Htilde-valued psi(X). -/
theorem physicalDeltaStableMap_sym (X : L.stableEnd D) :
    VolumeMatrices.symMap A n (L.physicalDeltaStableMap D X)=
      L.stableFormsMatrixMap D (L.stablePsi D X) := by
  apply Subtype.ext
  change L.gram*X.val.val+(L.gram*X.val.val).transpose=
    L.gram*X.val.val+X.val.val.transpose*L.gram
  rw [Matrix.transpose_mul,L.gram_symmetric]

/-- The entire Htilde is exactly the symmetrized deltaT lattice. -/
theorem physicalDeltaStableMap_sym_range :
    (LinearMap.range (L.physicalDeltaStableMap D)).map (VolumeMatrices.symMap A n)=
      LinearMap.range (L.stableFormsMatrixMap D) := by
  ext C
  constructor
  · rintro ⟨Y,⟨X,rfl⟩,rfl⟩
    exact ⟨L.stablePsi D X,(L.physicalDeltaStableMap_sym D X).symm⟩
  · rintro ⟨C,rfl⟩
    obtain ⟨X,rfl⟩ := L.stablePsi_surjective D C
    exact ⟨L.physicalDeltaStableMap D X,⟨X,rfl⟩,L.physicalDeltaStableMap_sym D X⟩

/-- The whole alternating condition is equivalent to psi-zero. -/
theorem physicalDeltaStableMap_mem_ker (X : L.stableEnd D) :
    L.physicalDeltaStableMap D X ∈ LinearMap.ker (VolumeMatrices.symMap A n) ↔
      X ∈ LinearMap.ker (L.stablePsi D) := by
  change VolumeMatrices.symMap A n (L.physicalDeltaStableMap D X)=0 ↔
    L.stablePsi D X=0
  rw [L.physicalDeltaStableMap_sym D]
  exact ⟨fun h => L.stableFormsMatrixMap_injective D
    (h.trans (L.stableFormsMatrixMap D).map_zero.symm),
    fun h => h ▸ (L.stableFormsMatrixMap D).map_zero⟩

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- The exact alternating intersection equals same deltaLie(JL), without saturation. -/
theorem physicalDeltaStableMap_intersection :
    LinearMap.range (L.physicalDeltaStableMap D) ⊓
      LinearMap.ker (VolumeMatrices.symMap A n)=
        LinearMap.range (L.deltaLieMatrix D) := by
  let m0 := L.geometricDilatationStage_identityDefect D 0
  let e := L.cotangentKernelEquiv D m0 (le_refl _)
  let eJ := L.integralExteriorCotangentEquiv D m0 (le_refl _)
  apply le_antisymm
  · rintro Y ⟨⟨X,rfl⟩,hX⟩
    let v : LinearMap.ker (L.stablePsi D) :=
      ⟨X,(L.physicalDeltaStableMap_mem_ker D X).mp hX⟩
    let ell := e.symm v
    let z := eJ.symm ell
    have he : L.cotangentTensorMap D m0 (le_refl _) ell=X :=
      congrArg Subtype.val (e.apply_symm_apply v)
    refine ⟨z,?_⟩
    change L.gram*(L.identityDualMatrix D m0 (eJ z))=L.gram*X.val.val
    rw [show eJ z=ell from eJ.apply_symm_apply ell,←L.cotangentTensorMap_matrix D m0 (le_refl _),he]
  · rintro Y ⟨z,rfl⟩
    let ell := eJ z
    let X := L.cotangentTensorMap D m0 (le_refl _) ell
    have he : L.physicalDeltaStableMap D X=L.deltaLieMatrix D z := by
      change L.gram*X.val.val=L.gram*(L.identityDualMatrix D m0 ell)
      rw [show X.val.val=L.identityDualMatrix D m0 ell from
        L.cotangentTensorMap_matrix D m0 (le_refl _) ell]
    exact ⟨⟨X,he⟩,(L.deltaLieMap D z).property⟩


/-- The same alternating carrier has exactly the deltaLie image as intersection. -/
theorem physicalDeltaStableMap_ker_comap :
    (LinearMap.range (L.physicalDeltaStableMap D)).comap
      (LinearMap.ker (VolumeMatrices.symMap A n)).subtype=
        LinearMap.range (L.deltaLieMap D) := by
  ext X
  constructor
  · intro hX
    have h : X.val ∈ LinearMap.range (L.physicalDeltaStableMap D) ⊓
        LinearMap.ker (VolumeMatrices.symMap A n) := ⟨hX,X.property⟩
    rw [L.physicalDeltaStableMap_intersection D] at h
    obtain ⟨z,hz⟩ := h
    exact ⟨z,Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    have h : L.deltaLieMatrix D z ∈
        LinearMap.range (L.physicalDeltaStableMap D) ⊓
          LinearMap.ker (VolumeMatrices.symMap A n) := by
      rw [L.physicalDeltaStableMap_intersection D]
      exact ⟨z,rfl⟩
    exact h.1


/-- The inclusion of Alt induces the left map in the quotient sequence. -/
def physicalAltQuotientMap :
    ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
      LinearMap.range (L.deltaLieMap D)) →ₗ[A]
        ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D)) :=
  (LinearMap.range (L.deltaLieMap D)).mapQ
    (LinearMap.range (L.physicalDeltaStableMap D))
    (LinearMap.ker (VolumeMatrices.symMap A n)).subtype (by
      rw [L.physicalDeltaStableMap_ker_comap D])

/-- Every alternating representative retains its same entire integral matrix class. -/
theorem physicalAltQuotientMap_mk
    (X : LinearMap.ker (VolumeMatrices.symMap A n)) :
    L.physicalAltQuotientMap D (Submodule.Quotient.mk X)=
      Submodule.Quotient.mk X.val := rfl

/-- The intersection identity makes the quotient inclusion injective. -/
theorem physicalAltQuotientMap_injective :
    Function.Injective (L.physicalAltQuotientMap D) := by
  rw [←LinearMap.ker_eq_bot]
  apply le_antisymm
  · intro q hq
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (L.deltaLieMap D)) q
    change (Submodule.Quotient.mk X.val :
      (Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D))=0 at hq
    have hX : X ∈ LinearMap.range (L.deltaLieMap D) := by
      rw [←L.physicalDeltaStableMap_ker_comap D]
      have hmem : X.val ∈ LinearMap.range (L.physicalDeltaStableMap D) :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range (L.physicalDeltaStableMap D))).mp hq
      exact hmem
    change (Submodule.Quotient.mk X :
      (LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
        LinearMap.range (L.deltaLieMap D))=0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hX
  · exact bot_le


/-- Same entire Htilde matrix image,viewed inside the image of sym. -/
def physicalHtildeInSymRange :
    Submodule A (LinearMap.range (VolumeMatrices.symMap A n)) :=
  (LinearMap.range (L.stableFormsMatrixMap D)).comap
    (LinearMap.range (VolumeMatrices.symMap A n)).subtype

/-- The source sym map on the same integral matrix quotient. -/
def physicalSymQuotientMap :
    ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D)) →ₗ[A]
      ((LinearMap.range (VolumeMatrices.symMap A n)) ⧸ L.physicalHtildeInSymRange D) :=
  (LinearMap.range (L.physicalDeltaStableMap D)).mapQ
    (L.physicalHtildeInSymRange D) (VolumeMatrices.symMap A n).rangeRestrict (by
      rintro X ⟨Y,rfl⟩
      change VolumeMatrices.symMap A n (L.physicalDeltaStableMap D Y) ∈
        LinearMap.range (L.stableFormsMatrixMap D)
      exact ⟨L.stablePsi D Y,(L.physicalDeltaStableMap_sym D Y).symm⟩)

/-- Every full matrix representative keeps its entire sym class. -/
theorem physicalSymQuotientMap_mk (X : Matrix (Fin n) (Fin n) A) :
    L.physicalSymQuotientMap D (Submodule.Quotient.mk X)=
      Submodule.Quotient.mk ((VolumeMatrices.symMap A n).rangeRestrict X) := rfl

/-- The image definition supplies every symmetric quotient class internally. -/
theorem physicalSymQuotientMap_surjective :
    Function.Surjective (L.physicalSymQuotientMap D) := by
  intro q
  obtain ⟨C,rfl⟩ := Submodule.mkQ_surjective (L.physicalHtildeInSymRange D) q
  obtain ⟨X,hX⟩ := C.property
  refine ⟨Submodule.Quotient.mk X,?_⟩
  rw [L.physicalSymQuotientMap_mk D]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hX)

/-- The quotient maps give the exact sequence of the two lattices and their intersection,
with the intersection taken before saturation. -/
theorem physicalQuotient_exact :
    Function.Exact (L.physicalAltQuotientMap D) (L.physicalSymQuotientMap D) := by
  apply LinearMap.exact_iff.mpr
  symm
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (L.deltaLieMap D)) a
    change L.physicalSymQuotientMap D (Submodule.Quotient.mk X.val)=0
    rw [L.physicalSymQuotientMap_mk D]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change VolumeMatrices.symMap A n X.val ∈ LinearMap.range (L.stableFormsMatrixMap D)
    have hX : VolumeMatrices.symMap A n X.val=0 := X.property
    rw [hX]
    exact Submodule.zero_mem _
  · intro hq
    obtain ⟨X,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (L.physicalDeltaStableMap D)) q
    change L.physicalSymQuotientMap D (Submodule.Quotient.mk X)=0 at hq
    rw [L.physicalSymQuotientMap_mk D] at hq
    have hC : VolumeMatrices.symMap A n X ∈
        LinearMap.range (L.stableFormsMatrixMap D) :=
      (Submodule.Quotient.mk_eq_zero (L.physicalHtildeInSymRange D)).mp hq
    obtain ⟨C,hC⟩ := hC
    obtain ⟨Y,hY⟩ := L.stablePsi_surjective D C
    have hZ : VolumeMatrices.symMap A n (X-L.physicalDeltaStableMap D Y)=0 := by
      rw [map_sub,L.physicalDeltaStableMap_sym D,hY,hC,sub_self]
    let Z : LinearMap.ker (VolumeMatrices.symMap A n) :=
      ⟨X-L.physicalDeltaStableMap D Y,hZ⟩
    refine ⟨Submodule.Quotient.mk Z,?_⟩
    rw [L.physicalAltQuotientMap_mk D]
    apply (Submodule.Quotient.eq _).mpr
    change (X-L.physicalDeltaStableMap D Y)-X ∈
      LinearMap.range (L.physicalDeltaStableMap D)
    have hsub : (X-L.physicalDeltaStableMap D Y)-X=
        -L.physicalDeltaStableMap D Y := by abel
    rw [hsub]
    exact (LinearMap.range (L.physicalDeltaStableMap D)).neg_mem ⟨Y,rfl⟩

/-- The same quotient sequence has the additive module lengths. -/
theorem physicalQuotient_length :
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸ LinearMap.range (L.physicalDeltaStableMap D))=
      Module.length A ((LinearMap.ker (VolumeMatrices.symMap A n)) ⧸
        LinearMap.range (L.deltaLieMap D))+
      Module.length A ((LinearMap.range (VolumeMatrices.symMap A n)) ⧸
        L.physicalHtildeInSymRange D) :=
  Module.length_eq_add_of_exact (L.physicalAltQuotientMap D)
    (L.physicalSymQuotientMap D) (L.physicalAltQuotientMap_injective D)
    (L.physicalSymQuotientMap_surjective D) (L.physicalQuotient_exact D)

end LocalDensityMass.BasedLattice
