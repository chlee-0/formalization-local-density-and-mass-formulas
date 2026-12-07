import LocalDensityMass.Foundations.FlatDescent.StableTensor
import LocalDensityMass.Geometry.Kernel.SchemeKernel.LatticeTensorKernelIntegral

/-! Exact kernels of the receiving matrix maps, without flatness. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]

local instance matrixKernelEndAddGroup : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance matrixKernelStageAddGroup (m : ℕ) : AddCommGroup (L.smoothStage m) :=
  Module.addCommMonoidToAddCommGroup A
local instance matrixKernelFormsAddGroup : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

-- The library equivalence is private; use the identical composition.
private def choKernelMatrixTensorEquiv : R ⊗[A] Matrix (Fin n) (Fin n) A ≃ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (TensorProduct.piRight A R R (fun _ : Fin n => Fin n → A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      TensorProduct.piRight A R R (fun _ : Fin n => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.AlgebraTensorModule.rid A R R)

-- A literal integral split projection; it uses no inverse of two.
private def choSymmetricRetract : Matrix (Fin n) (Fin n) A →ₗ[A]
    VolumeMatrices.symmetricLattice A n where
  toFun X := ⟨fun i j => X (min i j) (max i j), by
    apply Matrix.IsSymm.ext
    intro i j
    change X (min j i) (max j i) = X (min i j) (max i j)
    rw [min_comm j i, max_comm j i]⟩
  map_add' := by intro X Y; rfl
  map_smul' := by intro a X; rfl

private theorem choSymmetricRetract_left :
    (choSymmetricRetract (A:=A) (n:=n)).comp
      (VolumeMatrices.symmetricLattice A n).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  ext i j
  change X.val (min i j) (max i j) = X.val i j
  by_cases hij : i ≤ j
  · rw [min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := le_of_not_ge hij
    rw [min_eq_right hji, max_eq_left hji]
    exact Matrix.IsSymm.apply X.property i j

private theorem choSymmetricTensorSubtype_injective :
    Function.Injective ((VolumeMatrices.symmetricLattice A n).subtype.baseChange R) := by
  have ht := congrArg (fun f : VolumeMatrices.symmetricLattice A n →ₗ[A]
      VolumeMatrices.symmetricLattice A n => f.baseChange R)
    (choSymmetricRetract_left (A:=A) (n:=n))
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at ht
  have hl : Function.LeftInverse ((choSymmetricRetract (A:=A) (n:=n)).baseChange R)
      ((VolumeMatrices.symmetricLattice A n).subtype.baseChange R) :=
    fun X => DFunLike.congr_fun ht X
  exact hl.injective

/-- The receiving matrix kernel is the whole tensor inclusion kernel. -/
theorem stableTensorMatrix_kernel :
    LinearMap.ker (L.stableTensorMatrix D R) =
      LinearMap.ker ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange R) := by
  ext Z
  change choKernelMatrixTensorEquiv (A:=A) (n:=n) R
    ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange R Z) = 0 ↔ _
  exact (choKernelMatrixTensorEquiv (A:=A) (n:=n) R).map_eq_zero_iff

/-- The entire symmetric ambient tensor remains split in full receiving matrices.
This does not assert that the unsaturated Htilde inclusion is injective after base change. -/
theorem stableFormsTensorMatrix_kernel :
    LinearMap.ker (L.stableFormsTensorMatrix D R) =
      LinearMap.ker ((L.stableFormsMatrixMap D).baseChange R) := by
  ext Z
  change choKernelMatrixTensorEquiv (A:=A) (n:=n) R
    ((((VolumeMatrices.symmetricLattice A n).subtype.comp
      (L.stableFormsMatrixMap D)).baseChange R) Z) = 0 ↔ _
  rw [(choKernelMatrixTensorEquiv (A:=A) (n:=n) R).map_eq_zero_iff,
    LinearMap.baseChange_comp]
  change ((VolumeMatrices.symmetricLattice A n).subtype.baseChange R)
    ((L.stableFormsMatrixMap D).baseChange R Z) = 0 ↔ _
  constructor
  · intro h
    apply choSymmetricTensorSubtype_injective (A:=A) (n:=n) R
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

/-- Transfer through the same whole matrix-kernel equality. -/
theorem stableTensorMatrixKernel_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hr : 0<r,
      Nonempty (((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) ≃ₗ[A]
        (LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r))).restrictScalars A) ∧
      Nat.card (LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)))=
        Nat.card ((Matrix (Fin n) (Fin n) A) ⧸
          LinearMap.range (L.smoothStageMatrixMap (L.stabilizationIndex D))) ∧
      (letI : Algebra A κ := D.reduction.toAlgebra
        ∀ z : LinearMap.ker (L.stableTensorMatrix D (CongruenceRing D.uniformizer r)),
          ScalarExtension.map (D.densityResidueReduction r hr)
            (z : CongruenceRing D.uniformizer r ⊗[A] L.stableEnd D)=0) := by
  filter_upwards [L.stableTensorKernel_eventually D] with r hr
  obtain ⟨hrpos,⟨e⟩,hc,hz⟩ := hr
  let Rr := CongruenceRing D.uniformizer r
  let K0 := LinearMap.ker ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange Rr)
  let K1 := LinearMap.ker (L.stableTensorMatrix D Rr)
  let c : K0.restrictScalars A ≃ₗ[A] K1.restrictScalars A :=
    LinearEquiv.ofEq _ _ (congrArg
      (fun q : Submodule Rr (Rr ⊗[A] L.stableEnd D) => q.restrictScalars A)
      (L.stableTensorMatrix_kernel D Rr).symm)
  refine ⟨hrpos,⟨e.trans c⟩,(Nat.card_congr c.toEquiv.symm).trans hc,?_⟩
  letI : Algebra A κ := D.reduction.toAlgebra
  intro z
  change ScalarExtension.map (D.densityResidueReduction r hrpos)
    (z.val : Rr ⊗[A] L.smoothStage (L.stabilizationIndex D))=0
  have hv : ((c.symm z).val : Rr ⊗[A] L.smoothStage (L.stabilizationIndex D))=z.val := by rfl
  have hz' := hz (c.symm z)
  change ScalarExtension.map (D.densityResidueReduction r hrpos)
    ((c.symm z).val : Rr ⊗[A] L.smoothStage (L.stabilizationIndex D))=0 at hz'
  rw [hv] at hz'
  exact hz'

/-- Transfer through the same whole matrix-kernel equality. -/
theorem stableFormsTensorMatrixKernel_eventually :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ hr : 0<r,
      Nonempty (((VolumeMatrices.symmetricLattice A n) ⧸
        LinearMap.range (L.stableFormsMatrixMap D)) ≃ₗ[A]
        (LinearMap.ker (L.stableFormsTensorMatrix D (CongruenceRing D.uniformizer r))).restrictScalars A) ∧
      Nat.card (LinearMap.ker (L.stableFormsTensorMatrix D (CongruenceRing D.uniformizer r)))=
        Nat.card ((VolumeMatrices.symmetricLattice A n) ⧸
          LinearMap.range (L.stableFormsMatrixMap D)) ∧
      (letI : Algebra A κ := D.reduction.toAlgebra
        ∀ z : LinearMap.ker (L.stableFormsTensorMatrix D (CongruenceRing D.uniformizer r)),
          ScalarExtension.map (D.densityResidueReduction r hr)
            (z : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)=0) := by
  filter_upwards [L.stableFormsTensorKernel_eventually D] with r hr
  obtain ⟨hrpos,⟨e⟩,hc,hz⟩ := hr
  let Rr := CongruenceRing D.uniformizer r
  let K0 := LinearMap.ker ((L.stableFormsMatrixMap D).baseChange Rr)
  let K1 := LinearMap.ker (L.stableFormsTensorMatrix D Rr)
  let c : K0.restrictScalars A ≃ₗ[A] K1.restrictScalars A :=
    LinearEquiv.ofEq _ _ (congrArg
      (fun q : Submodule Rr (Rr ⊗[A] L.stableForms D) => q.restrictScalars A)
      (L.stableFormsTensorMatrix_kernel D Rr).symm)
  refine ⟨hrpos,⟨e.trans c⟩,(Nat.card_congr c.toEquiv.symm).trans hc,?_⟩
  letI : Algebra A κ := D.reduction.toAlgebra
  intro z
  change ScalarExtension.map (D.densityResidueReduction r hrpos)
    (z.val : Rr ⊗[A] L.stableForms D)=0
  have hv : ((c.symm z).val : Rr ⊗[A] L.stableForms D)=z.val := by rfl
  have hz' := hz (c.symm z)
  change ScalarExtension.map (D.densityResidueReduction r hrpos)
    ((c.symm z).val : Rr ⊗[A] L.stableForms D)=0 at hz'
  rw [hv] at hz'
  exact hz'

/-- Transfer through the same whole matrix-kernel equality. -/
theorem density_MatrixKernelTarget_card_eventually :
    ∀ᶠ r : ℕ in Filter.atTop,
      ∀ t : LinearMap.ker (L.stableFormsTensorMatrix D (CongruenceRing D.uniformizer r)),
      Nat.card {u : L.stableTensorUnits D (CongruenceRing D.uniformizer r) |
        L.stableTensorRhoDifference D _ u.val.val.snd=
          (t : CongruenceRing D.uniformizer r ⊗[A] L.stableForms D)}=
        Nat.card (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer r) := by
  filter_upwards [L.density_KernelTarget_card_eventually D] with r h
  intro t
  let Rr := CongruenceRing D.uniformizer r
  let z : Rr ⊗[A] L.stableForms D := t.val
  let t0 : LinearMap.ker ((L.stableFormsMatrixMap D).baseChange Rr) :=
    ⟨z,(congrArg
      (fun q : Submodule Rr (Rr ⊗[A] L.stableForms D) => z ∈ q)
      (L.stableFormsTensorMatrix_kernel D Rr)).mp t.property⟩
  exact h t0
end LocalDensityMass.BasedLattice
