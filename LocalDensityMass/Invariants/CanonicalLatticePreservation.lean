import LocalDensityMass.Foundations.Representations.NormTensorActionBasic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.TerminalKernelImage
import LocalDensityMass.Foundations.AffineGeometry.Points.IntegralPointDivisibility
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic

/-! Both universal source matrices act on B_i and ambient Z_i
tensor modules at every terminal stage, with full scalar-coordinate identities.
Intrinsic quotient action and special-fibre phi_i remain separate. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Ambient Z_i automorphism, with both kernel tests
retained through unramified integral isometries. -/
def kernelTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernelAmbient D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernelAmbient D i := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact L.tensorImagePointEquiv (L.quadraticKernelAmbient D i)
    (L.universalPoint D m)
    (fun v hv => L.universalPoint_preserves_intrinsic_image D m hm i v hv)

theorem kernelTensorEquiv_coordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernelAmbient D i) :
    L.scalarSubmoduleMap _ (L.kernelTensorEquiv D m hm i w) =
      (L.universalPoint D m).matrix *ᵥ L.scalarSubmoduleMap _ w ∧
    L.scalarSubmoduleMap _ ((L.kernelTensorEquiv D m hm i).symm w) =
      (L.universalPoint D m).inverse *ᵥ L.scalarSubmoduleMap _ w := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact L.tensorImagePointEquiv_coordinates _ (L.universalPoint D m) _ w

/-- The same universal point preserves the whole normalized quadratic
polynomial on B_i tensor module. -/
def normTensorIsometry (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
      D.uniformizer i D.uniformizer_irreducible.ne_zero).IsometryEquiv
        (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
          D.uniformizer i D.uniformizer_irreducible.ne_zero) := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact
    { toLinearEquiv := L.normTensorEquiv D m hm i
      map_app' := fun w => by
        rw [L.normTensorEquiv_eq_terminal D m hm i]
        exact L.terminalNormTensorEquiv_quadratic D m hm i
          (L.universalPoint D m) w }

theorem normTensorEquiv_quadratic (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
      (L.normTensorEquiv D m hm i w) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  rw [L.normTensorEquiv_eq_terminal D m hm i]
  exact L.terminalNormTensorEquiv_quadratic D m hm i
    (L.universalPoint D m) w

end LocalDensityMass.BasedLattice
