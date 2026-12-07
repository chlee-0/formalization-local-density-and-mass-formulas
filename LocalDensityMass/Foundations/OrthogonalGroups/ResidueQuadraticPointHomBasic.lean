import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTensorActionBasic
import LocalDensityMass.Foundations.Representations.TensorActionScalarNaturalityBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Whole quadratic and two-array receiving point group homomorphisms. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u

namespace LocalDensityMass.BasedLattice
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra A T] [Algebra κ T] [Algebra S T] [IsScalarTower A S T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
variable [tT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- True point-group hom into receiving whole quadratic isometries. -/
def changedResidualOrthogonalHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    NaiveOrthogonal.Point L.gram S →*
      Quadratic.orthogonalGroup (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let r := L.residueTensorComparison D (T := T) i
  refine { toFun := fun p => ⟨L.changedResidualTensorEquiv D i p,
    L.changedResidualTensorEquiv_quadratic D i p⟩, map_one' := ?_, map_mul' := ?_ }
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    have h : L.smoothPointResidualTensorEquiv D (S := S) i 1 = 1 :=
      (L.smoothPointResidualTensorHom D i).map_one
    change r.symm (TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i 1) (r z)) = z
    rw [h, TensorActionScalarChange.action_one]
    exact r.symm_apply_apply z
  · intro p q
    apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    have h : L.smoothPointResidualTensorEquiv D i (p*q) =
        L.smoothPointResidualTensorEquiv D i p * L.smoothPointResidualTensorEquiv D i q :=
      (L.smoothPointResidualTensorHom D i).map_mul p q
    change r.symm (TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i (p*q)) (r z)) =
      r.symm (TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i p)
        (r (r.symm (TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i q) (r z)))))
    rw [r.apply_symm_apply, h, TensorActionScalarChange.action_mul]
    rfl

/-- Both receiving matrix arrays form a full quadratic point hom. -/
def changedResidualQuadraticPointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    NaiveOrthogonal.Point L.gram S →*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) T).symm.toMonoidHom.comp (L.changedResidualOrthogonalHom D i)

end LocalDensityMass.BasedLattice
