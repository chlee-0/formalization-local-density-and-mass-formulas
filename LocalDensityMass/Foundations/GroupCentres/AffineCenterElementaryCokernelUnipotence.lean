import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingUnipotence
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingUnipotence
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingConilpotence
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingCokernel

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
local instance cokernelUnipotentHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance cokernelUnipotentAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra

private def cokernelUnipotentEnvelopingAffine : IsAffine (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance originalCokernelAffine : IsAffine (centralEnvelopingCokernelObject G).left :=
  inferInstanceAs (IsAffine (Spec _))

include hG in
/-- Same affine group cokernel inherits rational unipotence through inclusion. -/
theorem centralEnvelopingCokernel_unipotent :
    letI := centralEnvelopingCokernelGroup G hG
    SchemeLinear.IsUnipotent (centralEnvelopingCokernelObject G) := by
  letI envelopingTarget : GrpObj (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
    FrobeniusEnvelopingGroup.group κ
      (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
      (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
  letI := centralEnvelopingCokernelGroup G hG
  let R := PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)
  let B := centralEnvelopingCokernelAlgebra G
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) R).left := cokernelUnipotentEnvelopingAffine G
  letI targetCokernel : GrpObj (AffineEtaleReduction.affine (A := κ) B) := centralEnvelopingCokernelGroup G hG
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) B).left := inferInstanceAs (IsAffine (Spec _))
  let q := centralEnvelopingCokernelProjection G
  letI qGroup : IsMonHom q := centralEnvelopingCokernelProjection_isMonHom G hG
  have hinj : Function.Injective (AffineEtaleReduction.coordinates B q) := by
    intro x y hxy
    apply Subtype.ext
    have hn := AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap (k := κ) B
      (AffineEtaleReduction.coordinates B q)
    have hq : AffineEtaleReduction.affineMap (AffineEtaleReduction.coordinates B q) = q :=
      AffineEtaleReduction.affineMap_coordinates B (T := R) q
    have hn' := (congrArg (NaiveOrthogonal.affineOverHomEquiv B
      (AffineEtaleReduction.affine (A := κ) R)) hq).symm.trans hn
    have hp : NaiveOrthogonal.affineOverHomEquiv B (AffineEtaleReduction.affine (A := κ) R) q = B.val :=
      RightInvariantAffine.projection_coordinates (centralEnvelopingMap G)
    let c := NaiveOrthogonal.affineOverHomEquiv R (AffineEtaleReduction.affine (A := κ) R) (𝟙 _)
    have hc := hp.symm.trans hn'
    exact (AlgHom.congr_fun hc x).trans ((congrArg c hxy).trans (AlgHom.congr_fun hc y).symm)
  exact @SchemeLinear.unipotent_of_coordinates_injective κ inferInstance
    R inferInstance inferInstance envelopingTarget B inferInstance inferInstance targetCokernel
    q qGroup hinj (centralEnveloping_unipotent G)

end LocalDensityMass.AffineCenter
