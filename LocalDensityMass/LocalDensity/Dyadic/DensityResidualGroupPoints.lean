import LocalDensityMass.Geometry.Residual.ReducedResidualQuadraticTargetBasic
import LocalDensityMass.Foundations.OrthogonalGroups.OrthogonalActions
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Canonical self-base-change preserves the same whole residual Q. -/
def densityResidualSelfIsometry (i : ℕ) :
    letI := L.residualModule D i
    (ScalarExtension.quadratic (T := κ) (L.residualQuadratic D i)).IsometryEquiv
      (L.residualQuadratic D i) := by
  letI := L.residualModule D i
  refine { toLinearEquiv := TensorProduct.lid κ (L.Residual D i), map_app' := ?_ }
  have he : (L.residualQuadratic D i).comp
      (TensorProduct.lid κ (L.Residual D i)).toLinearMap =
        ScalarExtension.quadratic (T := κ) (L.residualQuadratic D i) := by
    apply baseChange_ext
    intro x
    simp only [QuadraticMap.comp_apply,TensorProduct.lid_tmul,
      one_smul,ScalarExtension.quadratic_tmul,Algebra.algebraMap_self,mul_one]
    change (L.residualQuadratic D i) ((1 : κ) • x) = (L.residualQuadratic D i) x
    rw [one_smul]
  intro x
  exact congrArg (fun q => q x) he

/-- H_i(kappa) points are same Q-preserving automorphisms. -/
def densityResidualOrthogonalPointsEquiv (i : ℕ) :
    (AffineEtaleReduction.affine (A := κ) κ ⟶
      Over.mk (L.residualReducedQuadraticProjection D i)) ≃ L.residualOrthogonalGroup D i := by
  letI := L.residualModule D i
  change (AffineEtaleReduction.affine (A := κ) κ ⟶
    AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) ≃
      Quadratic.orthogonalGroup (L.residualQuadratic D i)
  exact (AffineEtaleReduction.coordinatesEquiv (L.residualReducedQuadraticRing D i)).trans
    ((L.residualReducedQuadraticPointsEquiv D i κ).trans
      ((QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) κ).toEquiv.trans
        (L.densityResidualSelfIsometry D i).orthogonalGroupCongr.toEquiv))

/-- Cardinal comparison for reduced H_i and residual orthogonal group. -/
theorem density_residualOrthogonalPoints_card (i : ℕ) :
    Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      Over.mk (L.residualReducedQuadraticProjection D i)) =
        Nat.card (L.residualOrthogonalGroup D i) :=
  Nat.card_congr (L.densityResidualOrthogonalPointsEquiv D i)
end LocalDensityMass.BasedLattice
