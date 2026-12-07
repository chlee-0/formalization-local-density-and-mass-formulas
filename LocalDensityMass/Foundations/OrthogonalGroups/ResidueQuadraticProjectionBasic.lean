import LocalDensityMass.Foundations.FlatDescent.ResidueTensorComparisonBasic
import LocalDensityMass.Geometry.Residual.ResidualTensorQuotientBasic
import LocalDensityMass.Foundations.Representations.TerminalResidueScalarAction

/-! Receiving scalar comparison and whole residual quotient projection. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance originalResidualModule : Module κ (L.Residual D i) := L.residualModule D i
local instance originalResidualTower :
    letI : Algebra A κ := D.reduction.toAlgebra
    IsScalarTower A κ (L.Residual D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.residualModule_tower D i
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T] [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- The genuine receiving-linear old residue scalar comparison. -/
def residueTensorComparison :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[A] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact ScalarResidualQuotient.residueTensorEquiv A κ T (L.Residual D i) D.reduction_surjective

/-- Literal full norm-to-residual projection with all receiving coefficients. -/
def residueTensorProjection :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[A] L.normLattice D.uniformizer i →ₗ[T] T ⊗[κ] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.residueTensorComparison D i).symm.toLinearMap.comp (L.tensorResidualProjection D i)

theorem residueTensorProjection_tmul (a : T) (x : L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.residueTensorProjection D i (a ⊗ₜ[A] x) = a ⊗ₜ[κ] Submodule.Quotient.mk x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change (L.residueTensorComparison D i).symm (a ⊗ₜ[A] Submodule.Quotient.mk x) = _
  exact ScalarResidualQuotient.residueTensorEquiv_symm_tmul A κ T _ D.reduction_surjective a _

theorem residueTensorProjection_surjective :
    letI : Algebra A κ := D.reduction.toAlgebra
    Function.Surjective (L.residueTensorProjection D (T := T) i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro z
  obtain ⟨w, hw⟩ := L.tensorResidualProjection_surjective D i (L.residueTensorComparison D i z)
  refine ⟨w, ?_⟩
  change (L.residueTensorComparison D i).symm (L.tensorResidualProjection D i w) = z
  rw [hw, LinearEquiv.symm_apply_apply]

/-- The entire residue quadratic polynomial is the pullback of the
old normalized integral polynomial. No inverse two/polar substitute. -/
theorem residueTensorProjection_quadratic :
    letI : Algebra A κ := D.reduction.toAlgebra
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).comp
      (L.residueTensorProjection D i) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply baseChange_ext
  intro x
  change ScalarExtension.quadratic (L.residualQuadratic D i)
    (L.residueTensorProjection D i (1 ⊗ₜ[A] x)) = _
  rw [L.residueTensorProjection_tmul, ScalarExtension.quadratic_tmul,
    L.residualQuadratic_mk, L.tensorNormalizedQuadratic_tmul]
  simp only [mul_one]
  exact (IsScalarTower.algebraMap_apply A κ T (L.integralQValue D.uniformizer i x)).symm

/-- The whole scalar comparison is the comparison. -/
theorem residueTensorComparison_eq_terminal :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.residueTensorComparison D (T := T) i = L.terminalResidueScalarComparison D (T := T) i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact ScalarResidualQuotient.residueTensorEquiv_eq_comparison A κ T
    (L.Residual D i) D.reduction_surjective

/-- The entire projection equals the projection on all tensors. -/
theorem residueTensorProjection_eq_terminal :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.residueTensorProjection D (T := T) i = L.terminalResidueProjection D (T := T) i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul a x => rw [L.residueTensorProjection_tmul, L.terminalResidueProjection_tmul]

end LocalDensityMass.BasedLattice
