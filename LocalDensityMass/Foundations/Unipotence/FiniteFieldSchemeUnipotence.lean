import LocalDensityMass.Foundations.Unipotence.UnitriangularTwoPower
import LocalDensityMass.Foundations.Unipotence.SchemeLinearGeometricUnipotence
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  [LocallyOfFiniteType E.hom] [IsReduced E.left]
  (hE : IsPGroup 2 (AffineEtaleReduction.affine (A := k) K ⟶ E))

/-- Closed unitriangular embedding implies universal rational
unipotence by whole coaction descent, without a Milne-equivalence axiom. -/
theorem unipotent_of_unitriangular (h : Unitriangular.HasClosedGroupEmbedding E) : IsUnipotent E :=
  unipotent_of_geometric_two_group (K := AlgebraicClosure k) E
    (points_isTwoGroup_of_unitriangular E h _)

end LocalDensityMass.SchemeLinear
