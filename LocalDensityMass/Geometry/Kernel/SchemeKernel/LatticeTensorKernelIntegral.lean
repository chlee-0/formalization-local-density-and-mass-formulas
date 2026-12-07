import LocalDensityMass.Geometry.Kernel.SchemeKernel.LatticeTensorKernel
import LocalDensityMass.Foundations.GroupSchemes.SmallTarget

/-! Lattice-tensor kernels at sufficient depth, before the full matrix-coordinate
comparison. No receiving injection or caller depth/lift/cardinality certificate is used. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance latticeKernelEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance latticeKernelStageAddGroup (m : ℕ) : AddCommGroup (L.smoothStage m) :=
  Module.addCommMonoidToAddCommGroup A
local instance latticeKernelFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

include D in
/-- The nonzero lower scalar supplies both the depth and zero residue. -/
private theorem choLatticeKernel_eventually {N M : Type u}
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [Module.IsTorsionFree A M] (f : N →ₗ[A] M) (hf : Function.Injective f)
    (c : A) (hc : c ≠ 0) (h0 : M →ₗ[A] N) (fh0 : ∀ x, f (h0 x)=c • x) :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hr : 0<r,
      Nonempty ((M ⧸ LinearMap.range f) ≃ₗ[A]
        (LinearMap.ker (f.baseChange (CongruenceRing D.uniformizer r))).restrictScalars A) ∧
      Nat.card (LinearMap.ker (f.baseChange (CongruenceRing D.uniformizer r)))=
        Nat.card (M ⧸ LinearMap.range f) ∧
      (letI : Algebra A κ := D.reduction.toAlgebra
        ∀ z : LinearMap.ker (f.baseChange (CongruenceRing D.uniformizer r)),
          ScalarExtension.map (D.densityResidueReduction r hr)
            (z : CongruenceRing D.uniformizer r ⊗[A] N)=0) := by
  obtain ⟨s,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc D.uniformizer_irreducible
  apply Filter.eventually_atTop.mpr
  refine ⟨s+1,fun r hr => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  let r := s+1+k
  have hrpos : 0<r := by dsimp [r];omega
  let a : A := (↑u⁻¹ : A)*D.uniformizer^(k+1)
  have hac : a*c=D.uniformizer^r := by
    rw [hu]
    calc
      a*((u:A)*D.uniformizer^s)=
          ((↑u⁻¹:A)*(u:A))*(D.uniformizer^s*D.uniformizer^(k+1)) := by dsimp [a];ring
      _ = D.uniformizer^r := by rw [Units.inv_mul,one_mul,←pow_add];congr 1;dsimp [r];omega
  let h : M →ₗ[A] N := a • h0
  have fh (x : M) : f (h x)=D.uniformizer^r • x := by
    change f (a • h0 x)=_
    rw [map_smul,fh0,smul_smul,hac]
  let e := LatticeTensorKernel.equiv f hf (D.uniformizer^r)
    (pow_ne_zero r D.uniformizer_irreducible.ne_zero) h fh
  refine ⟨hrpos,⟨e⟩,Nat.card_congr e.toEquiv.symm,?_⟩
  letI : Algebra A κ := D.reduction.toAlgebra
  intro z
  obtain ⟨v,hv⟩ := e.surjective z
  obtain ⟨x,hx⟩ := (LinearMap.range f).mkQ_surjective v
  have hz : (z : CongruenceRing D.uniformizer r ⊗[A] N)=1 ⊗ₜ[A] (a • h0 x) := by
    rw [←hv,←hx]
    exact LatticeTensorKernel.equiv_mk f hf (D.uniformizer^r)
      (pow_ne_zero r D.uniformizer_irreducible.ne_zero) h fh x
  rw [hz,ScalarExtension.map_tmul,map_one]
  change (1:κ) ⊗ₜ[A] (a • h0 x)=0
  rw [TensorProduct.tmul_smul]
  change (D.reduction a * (1:κ)) ⊗ₜ[A] h0 x=0
  rw [mul_one]
  have ha : D.reduction a=0 := by
    dsimp [a]
    rw [map_mul,map_pow,D.reduction_uniformizer]
    simp
  change D.reduction a ⊗ₜ[A] h0 x=0
  rw [ha,TensorProduct.zero_tmul]

/-- The stable T inclusion has the whole Mat/T kernel size and zero residue. -/
theorem stableTensorKernel_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hr : 0<r,
      Nonempty (((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) ≃ₗ[A]
        (LinearMap.ker ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange
          (CongruenceRing D.uniformizer r))).restrictScalars A) ∧
      Nat.card (LinearMap.ker ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange
        (CongruenceRing D.uniformizer r)))=
        Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
          LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) ∧
      (letI : Algebra A κ := D.reduction.toAlgebra
        ∀ z : LinearMap.ker ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange
          (CongruenceRing D.uniformizer r)),
          ScalarExtension.map (D.densityResidueReduction r hr)
            (z.val : CongruenceRing D.uniformizer r ⊗[A]
              L.smoothStage (L.stabilizationIndex D))=0) :=
  choLatticeKernel_eventually (N:=L.smoothStage (L.stabilizationIndex D))
    (M:=Matrix (Fin n) (Fin n) A) D
    (L.smoothStageMatrixMap (L.stabilizationIndex D))
    (L.smoothStageMatrixMap_injective (L.stabilizationIndex D))
    ((2:A)*L.gram.det) (mul_ne_zero two_ne_zero L.initialEnd_gramBound.1)
    (L.smoothStageMatrixLower (L.stabilizationIndex D))
    (L.smoothStageMatrixLower_matrix (L.stabilizationIndex D))

/-- The entire Htilde inclusion has the Sym/Htilde kernel size and zero residue. -/
theorem stableFormsTensorKernel_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hr : 0<r,
      Nonempty (((VolumeMatrices.symmetricLattice A n) ⧸
        LinearMap.range (L.stableFormsMatrixMap D)) ≃ₗ[A]
        (LinearMap.ker ((L.stableFormsMatrixMap D).baseChange
          (CongruenceRing D.uniformizer r))).restrictScalars A) ∧
      Nat.card (LinearMap.ker ((L.stableFormsMatrixMap D).baseChange
        (CongruenceRing D.uniformizer r)))=
        Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
          LinearMap.range (L.stableFormsMatrixMap D)) ∧
      (letI : Algebra A κ := D.reduction.toAlgebra
        ∀ z : LinearMap.ker ((L.stableFormsMatrixMap D).baseChange
          (CongruenceRing D.uniformizer r)),
          ScalarExtension.map (D.densityResidueReduction r hr)
            (z : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)=0) :=
  choLatticeKernel_eventually D _ (L.stableFormsMatrixMap_injective D)
    ((4:A)*L.gram.det) (mul_ne_zero (by norm_num) L.initialEnd_gramBound.1)
    (L.stableFormsMatrixLower D) (L.stableFormsMatrixLower_matrix D)

/-- Every whole Htilde tensor-kernel target has the Cho fibre cardinality. -/
theorem density_KernelTarget_card_eventually :
    ∀ᶠ r : ℕ in Filter.atTop,
      ∀ t : LinearMap.ker ((L.stableFormsMatrixMap D).baseChange
          (CongruenceRing D.uniformizer r)),
      Nat.card {u : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
        L.stableTensorRhoDifference D _ u.val.val.snd=
          (t : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)}=
        Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) := by
  filter_upwards [L.stableFormsTensorKernel_eventually D] with r hr
  obtain ⟨hrpos,_,_,hz⟩ := hr
  intro t
  exact L.density_SmallTargetPoint_card D r hrpos _ (hz t)
end LocalDensityMass.BasedLattice
