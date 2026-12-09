import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingUnipotence
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation
import LocalDensityMass.Foundations.Unipotence.WittTwoAdditiveSubgroup
import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

local instance unipotentHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance unipotentAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra

private def originalEnvelopingAffine : IsAffine (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))).left :=
  inferInstanceAs (IsAffine (Spec _))
/-- Universal rational scheme unipotence of same constructed U(P(E)), no skew FG input. -/
theorem centralEnveloping_unipotent :
    letI envelopingTarget : GrpObj (AffineEtaleReduction.affine (A := κ)
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
      FrobeniusEnvelopingGroup.group κ
        (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
        (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
    letI := originalEnvelopingAffine G
    SchemeLinear.IsUnipotent (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) := by
  letI envelopingTarget : GrpObj (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
    FrobeniusEnvelopingGroup.group κ
      (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
      (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
  letI := originalEnvelopingAffine G
  exact FrobeniusEnvelopingUnipotence.unipotent
    (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
    (PrimitiveFrobeniusCoordinates.frobenius_smul κ _)

end LocalDensityMass.AffineCenter
