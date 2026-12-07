import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTensorActionBasic
import LocalDensityMass.Geometry.Residual.ResidualReceivingActionBasic
import LocalDensityMass.Foundations.Representations.TensorActionScalarNaturalityBasic

/-! Smooth-scalar-map law and whole comparison with the source operator. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.TensorActionScalarChange
variable {A R S T M : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
  [Algebra A R] [Algebra A S] [Algebra A T]
  [Algebra R T] [IsScalarTower A R T] [Algebra S T] [IsScalarTower A S T]
  [AddCommGroup M] [Module A M]

/-- Whole semilinear source values force equality of the receiving actions. -/
theorem action_sourceMap (φ : R →ₐ[A] S)
    (hφ : (IsScalarTower.toAlgHom A S T).comp φ = IsScalarTower.toAlgHom A R T)
    (e : R ⊗[A] M ≃ₗ[R] R ⊗[A] M) (f : S ⊗[A] M ≃ₗ[S] S ⊗[A] M)
    (h : ∀ x, ScalarExtension.map φ (e x) = f (ScalarExtension.map φ x)) :
    action (T := T) e = action (T := T) f := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
    rw [action_tmul, action_tmul, ← hφ, ← scalar_map_comp, h]
    simp only [ScalarExtension.map_tmul, map_one]
end LocalDensityMass.TensorActionScalarChange

namespace LocalDensityMass.BasedLattice
variable {A F κ R S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing R] [Algebra A R] [Algebra.Smooth A R]
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra A T] [Algebra κ T]
  [Algebra R T] [IsScalarTower A R T] [Algebra S T] [IsScalarTower A S T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable [tT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- Every old smooth-scalar map preserves the entire receiving quotient action. -/
theorem changedResidualTensorEquiv_sourceMap (φ : R →ₐ[A] S)
    (hφ : (IsScalarTower.toAlgHom A S T).comp φ = IsScalarTower.toAlgHom A R T)
    (p : NaiveOrthogonal.Point L.gram R) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.changedResidualTensorEquiv D (T := T) i p =
      L.changedResidualTensorEquiv D (T := T) i (NaiveOrthogonal.Point.map L.gram φ p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have h := TensorActionScalarChange.action_sourceMap (T := T) φ hφ
    (L.smoothPointResidualTensorEquiv D i p)
    (L.smoothPointResidualTensorEquiv D i (NaiveOrthogonal.Point.map L.gram φ p))
    (L.smoothPointResidualTensorEquiv_natural D i φ p)
  change (L.residueTensorComparison D i) ≪≫ₗ _ ≪≫ₗ (L.residueTensorComparison D i).symm = _
  rw [h]
  rfl
end LocalDensityMass.BasedLattice

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same restriction is the generic smooth-point norm action on the terminal source. -/
theorem normTensorEquiv_eq_smooth (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
    L.normTensorEquiv D m hm i =
      L.smoothPointNormTensorEquiv D i (L.universalPoint D m) := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : Module.Flat A (L.geometricDilatationStage D m).carrier := Algebra.Smooth.flat A (L.geometricDilatationStage D m).carrier
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  rw [(L.normTensorEquiv_coordinates D m hm i w).1,
    (L.smoothPointNormTensorEquiv_coordinates D i (L.universalPoint D m) w).1]

/-- Surjectivity of the quotient identifies the whole two quotient operators. -/
theorem residualTensorEquiv_eq_smooth (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
    L.residualTensorEquiv D m hm i =
      L.smoothPointResidualTensorEquiv D i (L.universalPoint D m) := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  apply LinearEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := L.tensorResidualProjection_surjective D i z
  rw [(L.residualTensorEquiv_projection D m hm i w).1,
    (L.smoothPointResidualTensorEquiv_projection D i (L.universalPoint D m) w).1,
    L.normTensorEquiv_eq_smooth D m hm i]

attribute [local instance] originalResidualModule originalResidualTower
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]

/-- Receiving scalar change agrees on the whole operator and hence its inverse. -/
theorem receivingResidualTensorEquiv_eq_changed :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
    L.receivingResidualTensorEquiv D m hm i =
      L.changedResidualTensorEquiv D (T := T) i (L.universalPoint D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  unfold receivingResidualTensorEquiv changedResidualTensorEquiv
  rw [L.residualTensorEquiv_eq_smooth D m hm i]

end LocalDensityMass.BasedLattice
