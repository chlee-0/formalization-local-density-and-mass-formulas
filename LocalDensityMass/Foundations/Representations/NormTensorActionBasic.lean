import LocalDensityMass.Geometry.Smoothening.SmoothImagePointRestrictionBasic
import LocalDensityMass.Foundations.Representations.TerminalNormTensorAction

/-! Same norm operator,preservation proof and endpoint. -/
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

/-- Source B_i automorphism. The terminal source constructs its
Smooth instance and every canonical preservation input. -/
def normTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact L.tensorImagePointEquiv (L.normLattice D.uniformizer i)
    (L.universalPoint D m)
    (fun v hv => L.universalPoint_preserves_norm_image D m hm i v hv)

/-- All tensor coordinates retain both whole matrix arrays. -/
theorem normTensorEquiv_coordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.scalarSubmoduleMap _ (L.normTensorEquiv D m hm i w) =
      (L.universalPoint D m).matrix *ᵥ L.scalarSubmoduleMap _ w ∧
    L.scalarSubmoduleMap _ ((L.normTensorEquiv D m hm i).symm w) =
      (L.universalPoint D m).inverse *ᵥ L.scalarSubmoduleMap _ w := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact L.tensorImagePointEquiv_coordinates _ (L.universalPoint D m) _ w

/-- Source action agrees with terminal action via inclusion. -/
theorem normTensorEquiv_eq_terminal (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    L.normTensorEquiv D m hm i =
      L.terminalNormTensorEquiv D m hm i (L.universalPoint D m) := by
  letI := L.geometricDilatationStage_moduleFlat D m
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  exact (L.normTensorEquiv_coordinates D m hm i w).1.trans
    (L.terminalNormTensorEquiv_coordinates D m hm i
      (L.universalPoint D m) w).1.symm

/-- The inverse equality is retained as a whole operator endpoint. -/
theorem normTensorEquiv_symm_eq_terminal (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.normTensorEquiv D m hm i).symm =
      (L.terminalNormTensorEquiv D m hm i (L.universalPoint D m)).symm := by
  rw [L.normTensorEquiv_eq_terminal D m hm i]

end LocalDensityMass.BasedLattice
