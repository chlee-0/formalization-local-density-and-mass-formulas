import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity
import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation

/-! Restriction along a subgroup morphism, with whole coaction and every-scalar operator comparisons. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {E H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj E] [GrpObj H]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)
  (j : H ⟶ E) [IsMonHom j]
local instance restrictionGL : GrpObj (Unitriangular.glObject k n) := NaiveOrthogonal.groupObject 0

/-- The group morphism itself constructs the restricted representation. -/
def restrictRepresentation : Representation H b :=
  ⟨j ≫ r.morphism,CategoryTheory.instIsMonHomComp _ _⟩

/-- Entire operator equation on every scalar algebra. -/
theorem restrictRepresentation_operators
    (T : Type u) [CommRing T] [Algebra k T] (p : affine (A := k) T ⟶ H) :
    operators H b (restrictRepresentation b r j) T p = operators E b r T (p ≫ j) := by
  change (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
    ((NaiveOrthogonal.affinePointsMulEquiv 0 T (p ≫ (j ≫ r.morphism))).matrix) =
      (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
        ((NaiveOrthogonal.affinePointsMulEquiv 0 T ((p ≫ j) ≫ r.morphism)).matrix)
  exact congrArg (fun z : affine (A := k) T ⟶ Unitriangular.glObject k n =>
    (LinearMap.toMatrixAlgEquiv (b.baseChange T)).symm
      ((NaiveOrthogonal.affinePointsMulEquiv 0 T z).matrix))
    (Category.assoc p j r.morphism).symm

variable [IsAffine E.left] [IsAffine H.left]

/-- The same restricted coaction is the coordinate pullback. -/
theorem restrictRepresentation_coaction :
    coaction H b (restrictRepresentation b r j) =
      (TensorProduct.map LinearMap.id (NaiveOrthogonal.globalPullback j).toLinearMap).comp
        (coaction E b r) := by
  ext v
  apply (TensorProduct.comm k V (coordinateRing H)).injective
  have he := coaction_evaluate E b r (universalPoint H ≫ j) v
  have hc : coordinates (coordinateRing E)
      ((universalPoint H ≫ j) ≫ (ComponentAffine.globalIso E).hom) =
        NaiveOrthogonal.globalPullback j := by
    rw [universalPoint,Category.assoc,← AffineFieldFlat.coordinate_expression,
      coordinates_affineMap]
  rw [hc,← restrictRepresentation_operators b r j] at he
  change (TensorProduct.comm k V (coordinateRing H))
    (coaction H b (restrictRepresentation b r j) v) = _
  have hid : coordinates (coordinateRing H)
      (universalPoint H ≫ (ComponentAffine.globalIso H).hom) =
        AlgHom.id k (coordinateRing H) := by
    rw [universalPoint,Iso.inv_hom_id]
    exact AffineGroupCoalgebra.coordinates_id _
  have hh := coaction_evaluate H b (restrictRepresentation b r j) (universalPoint H) v
  rw [hid] at hh
  simpa only [AlgHom.toLinearMap_id,TensorProduct.map_id,LinearMap.id_apply,
    LinearMap.comp_apply] using hh.trans he.symm
end LocalDensityMass.SchemeLinear
