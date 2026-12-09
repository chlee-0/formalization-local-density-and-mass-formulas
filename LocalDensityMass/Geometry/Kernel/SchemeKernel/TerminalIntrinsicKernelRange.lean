import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic
import LocalDensityMass.Geometry.Kernel.Quotients.LocalEtaleKernelNormAction

/-! The same intrinsic quotient, exact tensor inclusion range, and both
terminal norm-action projection squares. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The intrinsic-to-ambient equivalence retains the entire tensor
inclusion into the same norm tensor. -/
theorem terminalIntrinsicKernelInclusion (m i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernel D i) :
    (L.kernelAmbientToNorm D i).baseChange (L.geometricDilatationStage D m).carrier
        ((L.quadraticKernelAmbientEquiv D i).baseChange A
          (L.geometricDilatationStage D m).carrier _ _ w) =
      (L.quadraticKernel D i).subtype.baseChange (L.geometricDilatationStage D m).carrier w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a z => rfl

/-- Both intrinsic/ambient tensor maps have EXACTLY the same range;
no received image comparison or tensor-radical assertion. -/
theorem terminalIntrinsicKernelRange (m i : ℕ) :
    LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
      (L.geometricDilatationStage D m).carrier) =
        L.tensorKernelNormImage D (O := (L.geometricDilatationStage D m).carrier) i := by
  let k := (L.quadraticKernelAmbientEquiv D i).baseChange A
    (L.geometricDilatationStage D m).carrier _ _
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨k w, L.terminalIntrinsicKernelInclusion D m i w⟩
  · rintro ⟨z, rfl⟩
    refine ⟨k.symm z, ?_⟩
    calc
      _ = (L.kernelAmbientToNorm D i).baseChange (L.geometricDilatationStage D m).carrier
          (k (k.symm z)) := (L.terminalIntrinsicKernelInclusion D m i (k.symm z)).symm
      _ = _ := congrArg ((L.kernelAmbientToNorm D i).baseChange
          (L.geometricDilatationStage D m).carrier) (k.apply_symm_apply z)

end LocalDensityMass.BasedLattice
