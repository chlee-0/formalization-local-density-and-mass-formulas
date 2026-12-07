import LocalDensityMass.Lattice.HyperbolicNormAction
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTensorActionBasic
import LocalDensityMass.Foundations.Representations.TensorActionScalarNaturalityBasic

/-! Scalar change of the two norm-summand actions used in the
canonical quotient comparison of `lem:beta-hyperbolic-extension`. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra A T] [Algebra κ T] [Algebra S T] [IsScalarTower A S T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s i : ℕ)
variable [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "π" => D.uniformizer
local notation "extend" => L.hyperbolicNaivePoint D (fun _ : Fin 1 => s)

/-- The old norm inclusion intertwines the two actions after scalar change. -/
theorem hyperbolicChangedOldNorm_action (p : NaiveOrthogonal.Point L.gram S)
    (w : T ⊗[A] L.normLattice π i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (M).changedNormTensorEquiv D i (extend p)
        ((L.hyperbolicOldNormMap D s i).baseChange T w) =
      (L.hyperbolicOldNormMap D s i).baseChange T
        (L.changedNormTensorEquiv D i p w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact TensorActionScalarChange.action_projection (L.hyperbolicOldNormMap D s i)
    (L.smoothPointNormTensorEquiv D i p) ((M).smoothPointNormTensorEquiv D i (extend p))
    (L.hyperbolicOldNorm_action D s i p) w

/-- The added norm plane is fixed after scalar change to the receiving residue algebra. -/
theorem hyperbolicChangedPlaneNorm_action (p : NaiveOrthogonal.Point L.gram S)
    (v : T ⊗[A] (Fin 2 → A)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (M).changedNormTensorEquiv D i (extend p)
        ((L.hyperbolicPlaneNormMap D s i).baseChange T v) =
      (L.hyperbolicPlaneNormMap D s i).baseChange T v := by
  letI : Algebra A κ := D.reduction.toAlgebra
  have h := TensorActionScalarChange.action_projection (L.hyperbolicPlaneNormMap D s i)
    (1 : S ⊗[A] (Fin 2 → A) ≃ₗ[S] S ⊗[A] (Fin 2 → A))
    ((M).smoothPointNormTensorEquiv D i (extend p))
    (fun x => L.hyperbolicPlaneNorm_action D s i p x) v
  rw [TensorActionScalarChange.action_one] at h
  exact h

end LocalDensityMass.BasedLattice
