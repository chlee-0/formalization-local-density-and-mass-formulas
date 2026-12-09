import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReducedFieldBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedFieldPointsBasic
import LocalDensityMass.Foundations.FiniteGroups.FiniteReducedProducts
import LocalDensityMass.Geometry.Residual.ResidualFlatnessReduction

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

/-- True reducedness of the literal finite product, with mixed/zero/empty factors. -/
theorem residualProduct_reduced : IsReduced (L.residualProductTarget D).left := by
  apply FiniteReducedProduct.reduced κ (L.residualProductFamily D)
  · intro i
    exact (L.residualReducedQuadratic_geometry D i.val).1
  · intro i
    exact (L.residualReducedQuadratic_geometry D i.val).2
  · intro i
    letI := L.residualReducedQuadraticRing_reduced D i.val
    exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (L.residualReducedQuadraticRing D i.val))))

theorem residualProduct_global_reduced :
    _root_.IsReduced (NaiveOrthogonal.globalRing (L.residualProductTarget D)) := by
  letI := L.residualProduct_reduced D
  infer_instance

variable (K : Type u) [Field K] [Algebra κ K]
/-- Every field fibre is reduced. No closed/algebraic/finite receiving field. -/
theorem residualProductField_reduced :
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualProductTarget D)).left := by
  letI := (L.residualProduct_geometry D).1
  letI := L.residualProduct_reduced D
  exact AffineReducedField.field_reduced (L.residualProductTarget D) K

/-- Affine and finite-type structure of the Cartesian field fibre. -/
theorem residualProductField_geometry :
    IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualProductTarget D)).left ∧
    LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.residualProductTarget D)).hom := by
  letI := (L.residualProduct_geometry D).1
  letI := (L.residualProduct_geometry D).2
  exact AffineGeometricFinite.field_geometry (L.residualProductTarget D)
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)


variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
/-- Whole coordinate kernel is zero, without a flatness premise. -/
theorem residualProductCoordinateMap_injective :
    Function.Injective (L.residualProductCoordinateMap D m hm) := by
  letI := (L.residualProduct_geometry D).1
  letI : IsAffine (L.componentResidueObject D m).left := (L.componentResidue_geometry D m).1
  letI : IsAffine (Over.mk (L.componentResidueProjection D m)).left := (L.componentResidue_geometry D m).1
  letI := L.residualProduct_global_reduced D
  letI := L.residualProduct_scheme_surjective D m hm
  have hs := AffineFieldFlat.coordinate_surjective (L.residualProductMap D m hm)
  exact PrimeSurjectiveReduced.injective (L.residualProductCoordinateMap D m hm).toRingHom
    hs.1

/-- Entire receiving tensor coordinate kernel is zero over every field extension. -/
theorem residualProductFieldCoordinateMap_injective :
    Function.Injective (L.residualProductFieldCoordinateMap D m hm K) := by
  let R := NaiveOrthogonal.globalRing (L.residualProductTarget D)
  letI : Algebra K (R ⊗[κ] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (NaiveOrthogonal.globalRing (L.componentResidueObject D m) ⊗[κ] K) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.residualProduct_global_reduced D
  letI : _root_.IsReduced (R ⊗[κ] K) := FiniteFieldReducedTensor.reduced κ R K
  exact PrimeSurjectiveReduced.injective (L.residualProductFieldCoordinateMap D m hm K).toRingHom
    (L.residualProductFieldMap_surjective D m hm K).1

end LocalDensityMass.BasedLattice
