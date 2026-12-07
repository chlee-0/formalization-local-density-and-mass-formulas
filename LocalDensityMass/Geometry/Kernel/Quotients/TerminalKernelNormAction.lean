import LocalDensityMass.Foundations.Representations.TerminalNormTensorAction
import LocalDensityMass.Geometry.Kernel.SchemeKernel.TerminalKernelImage

/-! Terminal flatness compares the exact kernel tensor image
with its whole ambient image. The same terminal norm action and inverse
then restrict, retaining both entire matrix-coordinate laws. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Entire kernel-to-norm inclusion square at the same stage;
zero, sums and all pure-tensor coefficients are retained. -/
theorem terminalKernelNormInclusion_coordinates (m i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernelAmbient D i) :
    L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
        (L.normLattice D.uniformizer i)
        ((L.kernelAmbientToNorm D i).baseChange (L.geometricDilatationStage D m).carrier w) =
      L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
        (L.quadraticKernelAmbient D i) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a z =>
    rw [LinearMap.baseChange_tmul, scalarSubmoduleMap_tmul, scalarSubmoduleMap_tmul]
    rfl

/-- Source flatness compares the exact tensor-kernel image inside B_i
with the same ambient intrinsic image, without a received equality. -/
theorem terminalKernelNormImage_mem_iff_coordinates (m i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    w ∈ L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i ↔
      L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
          (L.normLattice D.uniformizer i) w ∈
        LinearMap.range (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
          (L.quadraticKernelAmbient D i)) := by
  letI := L.geometricDilatationStage_moduleFlat D m
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (L.terminalKernelNormInclusion_coordinates D m i z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
    exact (L.terminalKernelNormInclusion_coordinates D m i z).trans hz

variable [IsAdicComplete (maximalIdeal A) A]

/-- Both matrices preserve and reflect the exact intrinsic image
at terminal stage, using the source law. -/
theorem terminalPoint_intrinsic_image_iff (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (v : Fin n → (L.geometricDilatationStage D m).carrier) :
    p.matrix *ᵥ v ∈ LinearMap.range (L.scalarSubmoduleMap
        (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i)) ↔
      v ∈ LinearMap.range (L.scalarSubmoduleMap
        (O := (L.geometricDilatationStage D m).carrier) (L.quadraticKernelAmbient D i)) := by
  constructor
  · intro h
    have h' := L.terminalPoint_preserves_intrinsic_image D m hm i p⁻¹ (p.matrix *ᵥ v) h
    change p.inverse *ᵥ (p.matrix *ᵥ v) ∈ _ at h'
    rw [Matrix.mulVec_mulVec, p.inverse_mul, Matrix.one_mulVec] at h'
    exact h'
  · exact L.terminalPoint_preserves_intrinsic_image D m hm i p v

/-- Same terminal norm action preserves and reflects membership in the kernel tensor image inside the norm tensor. -/
theorem terminalNormTensorEquiv_kernel_iff (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.terminalNormTensorEquiv D m hm i p w ∈
        L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i ↔
      w ∈ L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  simp only [L.terminalKernelNormImage_mem_iff_coordinates D m i]
  rw [(L.terminalNormTensorEquiv_coordinates D m hm i p w).1]
  exact L.terminalPoint_intrinsic_image_iff D m hm i p _

/-- The inverse terminal norm action retains exactly the same kernel image. -/
theorem terminalNormTensorEquiv_symm_kernel_iff (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    (L.terminalNormTensorEquiv D m hm i p).symm w ∈
        L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i ↔
      w ∈ L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  have h := L.terminalNormTensorEquiv_kernel_iff D m hm i p
    ((L.terminalNormTensorEquiv D m hm i p).symm w)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Restriction of the same terminal norm equivalence and its inverse to the exact tensor-kernel image. -/
def terminalKernelNormAction (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
    L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  let f := L.terminalNormTensorEquiv D m hm i p
  exact
    { toFun := fun w => ⟨f w, (L.terminalNormTensorEquiv_kernel_iff D m hm i p w).mpr w.property⟩
      invFun := fun w => ⟨f.symm w, (L.terminalNormTensorEquiv_symm_kernel_iff D m hm i p w).mpr w.property⟩
      left_inv := fun w => Subtype.ext (f.symm_apply_apply w)
      right_inv := fun w => Subtype.ext (f.apply_symm_apply w)
      map_add' := fun x y => Subtype.ext (f.map_add x y)
      map_smul' := fun a x => Subtype.ext (f.map_smul a x) }

/-- Both whole coordinate equations are the same forward/inverse matrix
arrays on every terminal kernel tensor vector. -/
theorem terminalKernelNormAction_coordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i) :
    L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        (L.terminalKernelNormAction D m hm i p w).val =
        p.matrix *ᵥ L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val ∧
      L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        ((L.terminalKernelNormAction D m hm i p).symm w).val =
        p.inverse *ᵥ L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val := by
  exact L.terminalNormTensorEquiv_coordinates D m hm i p w.val

/-- Same universal point restricts its norm action. -/
def universalKernelNormAction (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
    L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i :=
  L.terminalKernelNormAction D m hm i (L.universalPoint D m)

/-- Both universal matrix arrays remain on the same entire kernel image. -/
theorem universalKernelNormAction_coordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i) :
    L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        (L.universalKernelNormAction D m hm i w).val =
        (L.universalPoint D m).matrix *ᵥ
          L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val ∧
      L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
        ((L.universalKernelNormAction D m hm i).symm w).val =
        (L.universalPoint D m).inverse *ᵥ
          L.scalarSubmoduleMap (L.normLattice D.uniformizer i) w.val := by
  exact L.terminalKernelNormAction_coordinates D m hm i (L.universalPoint D m) w
end LocalDensityMass.BasedLattice
