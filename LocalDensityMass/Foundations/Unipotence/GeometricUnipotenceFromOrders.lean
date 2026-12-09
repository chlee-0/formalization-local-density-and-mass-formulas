import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence
import LocalDensityMass.Foundations.Representations.GeometricUnitriangularFixedVectors
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateMatrices
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinatePointEquiv

/-! Over a closed algebraic extension of a finite characteristic-two field,
rational two-groups give universal rational scheme unipotence.
The faithful matrices come from the group's coordinate coaction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.GeometricUnitriangular
attribute [local instance] Over.cartesianMonoidalCategory
variable {K : Type u} [Field K]
  (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Every affine FT group constructs its faithful finite rational-point
matrices; no unitriangular embedding or point faithfulness certificate. -/
theorem coordinate_faithful_matrices :
    ∃ n : ℕ, ∃ jM : (AffineEtaleReduction.affine (A := K) K ⟶ E) →*
      Matrix (Fin n) (Fin n) K, Function.Injective jM := by
  let R := NaiveOrthogonal.globalRing E
  letI := AffineCoordinateModel.coordinateGroup K E
  letI := AffineCoordinateModel.coordinateFinite K E
  let n := AffineFiniteCoordinate.dimension (k := K) R
  let e := AffineCoordinateModel.pointCoordinates K E K
  let f := AffineFiniteCoordinate.matrixRepresentation (k := K) R K
  refine ⟨n,(matrixHom n).comp (f.comp e.toMonoidHom),?_⟩
  exact (matrixHom_injective n).comp
    ((AffineFiniteCoordinate.matrixRepresentation_injective (k := K) R K).comp e.injective)
end LocalDensityMass.GeometricUnitriangular

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left]

include k in
/-- Whole coaction detection upgrades common rational fixed vectors to
universal rational unipotence over the closed receiving field. E need not
have a model over k. Only algebraicity of the receiving field is used. -/
theorem unipotent_of_closed_field_two_group
    (hE : IsPGroup 2 (AffineEtaleReduction.affine (A := K) K ⟶ E)) : IsUnipotent E := by
  intro V _ _ _ _ n b r
  let R := coordinateRing E
  letI : Algebra.FiniteType K R := ComponentAffine.globalFiniteType E
  letI : _root_.IsReduced R := inferInstance
  letI : _root_.IsReduced (K ⊗[K] R) :=
    isReduced_of_injective (Algebra.TensorProduct.lid K R).toRingHom
      (Algebra.TensorProduct.lid K R).injective
  obtain ⟨s,jM,hj⟩ := GeometricUnitriangular.coordinate_faithful_matrices E
  obtain ⟨z,hz,hfix⟩ := LinearTwoGroupFixedVectors.common_fixed (k := k) jM hj
    (operators E b r K) hE
  apply CoactionInvariants.invariant_of_geometric_fixed K (coaction E b r)
  refine ⟨z,hz,?_⟩
  intro p
  have h := hfix (AffineEtaleReduction.affineMap p ≫ universalPoint E)
  rw [operators_coaction] at h
  simpa only [universalPoint,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    AffineEtaleReduction.coordinates_affineMap] using h
end LocalDensityMass.SchemeLinear
