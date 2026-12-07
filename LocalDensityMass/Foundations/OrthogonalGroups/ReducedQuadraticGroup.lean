import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupBasic
import LocalDensityMass.Geometry.Residual.ReducedResidualQuadraticTargetBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroupBasic

/-! The same reduced H_i is now an affine group; its inclusion preserves unit/product/inverse and is Mono. The source phi_i group
diagrams are a separate next obligation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Reduced residual target group, derived from its full group
and finite-field tensor reducedness, with zero spaces retained. -/
def residualReducedQuadraticGroup (i : ℕ) :
    GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := by
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  exact ReducedAffineGroup.groupObject (k := κ) (L.residualQuadraticRing D i)

/-- Both entire reduced-to-full unit and multiplication inclusion diagrams. -/
theorem residualReducedQuadraticInclusion_isMonHom (i : ℕ) :
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    IsMonHom (L.residualReducedQuadraticInclusionOver D i) := by
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  exact ReducedAffineGroup.inclusion_isMonHom (k := κ) (L.residualQuadraticRing D i)

/-- The same full-target inclusion is Mono over the residue base. -/
theorem residualReducedQuadraticInclusion_mono (i : ℕ) :
    Mono (L.residualReducedQuadraticInclusionOver D i) := by
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  exact ReducedAffineGroup.inclusion_mono (k := κ) (L.residualQuadraticRing D i)

/-- Both inverse maps commute with the old inclusion. -/
theorem residualReducedQuadraticInclusion_inv (i : ℕ) :
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    GrpObj.inv ≫ L.residualReducedQuadraticInclusionOver D i =
      L.residualReducedQuadraticInclusionOver D i ≫ GrpObj.inv := by
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  exact ReducedAffineGroup.inclusion_inv (k := κ) (L.residualQuadraticRing D i)

/-- Every scheme test recovers the reduced coordinate group,
without assuming smoothness or reducedness of its global sections. -/
def residualReducedQuadraticSchemePointsMulEquiv (i : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
    letI := L.residualReducedQuadraticGroup D i
    letI := ReducedAffineGroup.algebraPointGroup (k := κ) (L.residualQuadraticRing D i)
      (T := NaiveOrthogonal.globalRing X)
    (X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) ≃*
      (L.residualReducedQuadraticRing D i →ₐ[κ] NaiveOrthogonal.globalRing X) := by
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) :=
    L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI := ReducedAffineGroup.algebraPointGroup (k := κ) (L.residualQuadraticRing D i)
    (T := NaiveOrthogonal.globalRing X)
  exact ReducedAffineGroup.schemePointsMulEquiv (k := κ) (L.residualQuadraticRing D i) X

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Reduced-source phi_i group diagrams follow from the same full map diagrams.
The single unresolved full IsMonHom premise is retained explicitly. -/
theorem residueReducedQuadraticMap_isMonHom_of_full (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
    IsMonHom (L.residueQuadraticMap D m hm i) →
      IsMonHom (L.residueReducedQuadraticMap D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
  intro hfull
  letI := L.residualReducedQuadraticInclusion_isMonHom D i
  letI := L.residualReducedQuadraticInclusion_mono D i
  have hc : IsMonHom (L.residueReducedQuadraticMap D m hm i ≫
      L.residualReducedQuadraticInclusionOver D i) := by
    rw [L.residueReducedQuadraticMap_comp D m hm i]
    exact hfull
  letI := hc
  exact ReducedAffineGroup.isMonHom_of_mono_comp
    (L.residueReducedQuadraticMap D m hm i) (L.residualReducedQuadraticInclusionOver D i)
end LocalDensityMass.BasedLattice
