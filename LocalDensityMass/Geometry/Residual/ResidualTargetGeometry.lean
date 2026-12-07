import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReducedFieldGeometry
import LocalDensityMass.Geometry.Residual.ResidualTargetGeometryBasic

/-! Product geometry and entire phi coordinate kernels.
Geometric reducedness and smoothness do not assert flatness of phi. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

variable (K : Type u) [Field K] [Algebra κ K]
/-- Geometric smoothness of same product target, derived from reducedness. -/
theorem residualProductField_smooth [IsAlgClosed K] :
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualProductTarget D)).hom := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let H := L.residualProductTarget D
  letI : GrpObj H := L.residualProductGroup D
  letI : GrpObj (T.obj H) := Functor.grpObjObj (F := T)
  letI := (L.residualProductField_geometry D K).1
  letI := (L.residualProductField_geometry D K).2
  letI := L.residualProductField_reduced D K
  exact AffineReducedField.smooth (T.obj H)

theorem residualProductField_global_smooth [IsAlgClosed K] :
    Algebra.Smooth K (NaiveOrthogonal.globalRing
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.residualProductTarget D))) := by
  letI := (L.residualProductField_geometry D K).1
  letI := L.residualProductField_smooth D K
  exact AffineReducedField.global_smooth _

end LocalDensityMass.BasedLattice
