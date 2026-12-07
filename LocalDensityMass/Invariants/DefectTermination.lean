import LocalDensityMass.Foundations.CotangentTheory.AdaptedRelationLength

noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The recursive defect reaches zero within its initial natural length.
This is a numerical statement, not a global smoothness assertion. -/
theorem geometricDilatationStage_identityDefect_le_sub
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    L.geometricDilatationStage_identityDefect D m ≤
      L.geometricDilatationStage_identityDefect D 0 - m := by
  induction m with
  | zero => simp only [Nat.sub_zero, le_refl]
  | succ m ih =>
      have hle := L.geometricDilatationStage_identityDefect_step_le D m
      by_cases hp : 0 < L.geometricDilatationStage_identityDefect D m
      · have hlt := L.geometricDilatationStage_identityDefect_step_lt D m hp
        omega
      · omega

/-- Every stage at or beyond the initial defect has zero identity torsion length. -/
theorem geometricDilatationStage_identityDefect_eq_zero_of_initial_le
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    L.geometricDilatationStage_identityDefect D m = 0 := by
  have h := L.geometricDilatationStage_identityDefect_le_sub D m
  omega

/-- Positive defect gives ν < λ for the literal single-step torsion map. -/
theorem geometricDilatationStage_stepTorsionCokernel_lt_kernel
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
    (hp : 0 < L.geometricDilatationStage_identityDefect D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
    letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
    letI : IsScalarTower A κ (AlgebraicClosure κ) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let f := AffineEtaleReduction.Chain.stepDifferentialMap F κ (AlgebraicClosure κ)
      D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
      (L.geometricDilatationStage D m)
    TorsionComparison.cokernelLength D f < TorsionComparison.kernelLength D f := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  letI : SMul A (AlgebraicClosure κ) := Algebra.toSMul
  letI : SMul κ (AlgebraicClosure κ) := Algebra.toSMul
  letI : IsScalarTower A κ (AlgebraicClosure κ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (AffineEtaleReduction.Chain.step_identityDefect_lt_iff F κ (AlgebraicClosure κ)
    D.reduction_surjective D.uniformizer D.reduction_kernel D.uniformizer_irreducible.ne_zero
    (L.geometricDilatationStage D m) D).mp
  change L.geometricDilatationStage_identityDefect D (m + 1) <
    L.geometricDilatationStage_identityDefect D m
  exact L.geometricDilatationStage_identityDefect_step_lt D m hp

end LocalDensityMass.BasedLattice
