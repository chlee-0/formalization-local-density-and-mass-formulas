import LocalDensityMass.Geometry.Kernel.SchemeKernel.TerminalIntrinsicKernelRange
import LocalDensityMass.Geometry.Residual.TensorResidualProjectionBasic
import LocalDensityMass.Geometry.Kernel.Quotients.TerminalKernelNormAction

/-! Exact quotient descent using the generic equivalence,
intrinsic range, and the same quotient projection. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Identity equivalence and intrinsic inclusion construct
the entire range input of the generic quotient equivalence. -/
theorem terminalIntrinsicQuotientRange (m i : ℕ) :
    LinearMap.range ((LinearEquiv.refl (L.geometricDilatationStage D m).carrier
      ((L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i)).toLinearMap.comp
        ((L.quadraticKernel D i).subtype.baseChange (L.geometricDilatationStage D m).carrier)) =
      L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  calc
    _ = LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
        (L.geometricDilatationStage D m).carrier) := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨w, rfl⟩
    _ = _ := L.terminalIntrinsicKernelRange D m i

/-- The same Residual tensor has its exact receiving-linear
presentation modulo kernel image. No supplied e/hZ. -/
def terminalIntrinsicQuotientPresentation (m i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
      ((L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) ⧸
        L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i :=
  ScalarResidualQuotient.quotientEquiv (L.quadraticKernel D i)
    (L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i)
    (LinearEquiv.refl (L.geometricDilatationStage D m).carrier _)
    (L.terminalIntrinsicQuotientRange D m i)

/-- Every quotient representative retains its source coefficient. -/
theorem terminalIntrinsicQuotientPresentation_tmul (m i : ℕ)
    (a : (L.geometricDilatationStage D m).carrier) (x : L.normLattice D.uniformizer i) :
    L.terminalIntrinsicQuotientPresentation D m i (a ⊗ₜ[A] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (a ⊗ₜ[A] x) := by
  exact ScalarResidualQuotient.quotientEquiv_tmul_mk (L.quadraticKernel D i)
    (L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i)
    (LinearEquiv.refl (L.geometricDilatationStage D m).carrier _)
    (L.terminalIntrinsicQuotientRange D m i) a x

/-- Entire quotient projection, including zero/sums/all tensors. -/
theorem terminalIntrinsicQuotientPresentation_projection (m i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.terminalIntrinsicQuotientPresentation D m i (L.tensorResidualProjection D i w) =
      Submodule.Quotient.mk w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.Quotient.mk_zero]
  | add w z hw hz => simp only [map_add, hw, hz, Submodule.Quotient.mk_add]
  | tmul a x => exact L.terminalIntrinsicQuotientPresentation_tmul D m i a x

/-- The same projection is onto the entire Residual tensor. -/
theorem terminalResidualProjection_surjective (m i : ℕ) :
    Function.Surjective (L.tensorResidualProjection D
      (S := (L.geometricDilatationStage D m).carrier) i) := by
  intro z
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective
    (L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i)
    (L.terminalIntrinsicQuotientPresentation D m i z)
  exact ⟨w, (L.terminalIntrinsicQuotientPresentation D m i).injective
    ((L.terminalIntrinsicQuotientPresentation_projection D m i w).trans hw)⟩

variable [IsAdicComplete (maximalIdeal A) A]

/-- Both directions of the same terminal norm action give exact image
map equality on kernel, without a received preservation premise. -/
theorem terminalNormTensorEquiv_kernelImage_map (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i).map
      (L.terminalNormTensorEquiv D m hm i p).toLinearMap =
        L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (L.terminalNormTensorEquiv_kernel_iff D m hm i p w).mpr hw
  · intro hx
    refine ⟨(L.terminalNormTensorEquiv D m hm i p).symm x, ?_, ?_⟩
    · exact (L.terminalNormTensorEquiv_symm_kernel_iff D m hm i p x).mpr hx
    · exact (L.terminalNormTensorEquiv D m hm i p).apply_symm_apply x

/-- Same quotient tensor action descended from norm action. -/
def terminalIntrinsicResidualTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i :=
  let P := L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i
  let e := Submodule.Quotient.equiv P P (L.terminalNormTensorEquiv D m hm i p)
    (L.terminalNormTensorEquiv_kernelImage_map D m hm i p)
  L.terminalIntrinsicQuotientPresentation D m i ≪≫ₗ e ≪≫ₗ
    (L.terminalIntrinsicQuotientPresentation D m i).symm

/-- Both entire quotient squares retain the same norm action and
inverse on every vector, with all coefficients intact. -/
theorem terminalIntrinsicResidualTensorEquiv_projection (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.terminalIntrinsicResidualTensorEquiv D m hm i p (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i (L.terminalNormTensorEquiv D m hm i p w) ∧
      (L.terminalIntrinsicResidualTensorEquiv D m hm i p).symm (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i ((L.terminalNormTensorEquiv D m hm i p).symm w) := by
  let P := L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i
  let c := L.terminalIntrinsicQuotientPresentation D m i
  let e := Submodule.Quotient.equiv P P (L.terminalNormTensorEquiv D m hm i p)
    (L.terminalNormTensorEquiv_kernelImage_map D m hm i p)
  constructor
  · apply c.injective
    change c (c.symm (e (c (L.tensorResidualProjection D i w)))) = _
    calc
      _ = e (Submodule.Quotient.mk w) :=
        (c.apply_symm_apply _).trans
          (congrArg e (L.terminalIntrinsicQuotientPresentation_projection D m i w))
      _ = Submodule.Quotient.mk (L.terminalNormTensorEquiv D m hm i p w) := rfl
      _ = _ := (L.terminalIntrinsicQuotientPresentation_projection D m i _).symm
  · apply c.injective
    change c (c.symm (e.symm (c (L.tensorResidualProjection D i w)))) = _
    calc
      _ = e.symm (Submodule.Quotient.mk w) :=
        (c.apply_symm_apply _).trans
          (congrArg e.symm (L.terminalIntrinsicQuotientPresentation_projection D m i w))
      _ = Submodule.Quotient.mk ((L.terminalNormTensorEquiv D m hm i p).symm w) := rfl
      _ = _ := (L.terminalIntrinsicQuotientPresentation_projection D m i _).symm

/-- Same universal point, quotient and inverse action. -/
def universalIntrinsicResidualTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i :=
  L.terminalIntrinsicResidualTensorEquiv D m hm i (L.universalPoint D m)

/-- Both whole universal quotient squares use exactly the norm action. -/
theorem universalIntrinsicResidualTensorEquiv_projection (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.universalIntrinsicResidualTensorEquiv D m hm i (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i
          (L.terminalNormTensorEquiv D m hm i (L.universalPoint D m) w) ∧
      (L.universalIntrinsicResidualTensorEquiv D m hm i).symm (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i
          ((L.terminalNormTensorEquiv D m hm i (L.universalPoint D m)).symm w) := by
  exact L.terminalIntrinsicResidualTensorEquiv_projection D m hm i (L.universalPoint D m) w
end LocalDensityMass.BasedLattice
