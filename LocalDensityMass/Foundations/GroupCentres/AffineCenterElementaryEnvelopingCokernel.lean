import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineNormalCokernel
import LocalDensityMass.Foundations.Representations.PrimitiveEnvelopingCharacterDetection
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryEnvelopingEvaluation
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusEnvelopingCommutativeGroup

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]
  (hG : SchemeLinear.IsUnipotent G)
local instance initialCokernelHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance cokernelAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance cokernelGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance cokernelAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
private def cokernelEnvelopingGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))) :=
  FrobeniusEnvelopingGroup.group κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
    (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
private def cokernelEnvelopingAffine : IsAffine (AffineEtaleReduction.affine (A := κ)
    (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))).left :=
  inferInstanceAs (IsAffine (Spec _))
private def cokernelMap :
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    IsMonHom (centralEnvelopingMap G) := by
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  exact (centralEnvelopingMap_group_closed G hG).1
local instance cokernelGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

include hG in
/-- Normality is derived from the same enveloping law,on every scheme test. -/
theorem centralEnvelopingMap_image_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    letI := cokernelMap G hG
    (GroupSchemeKernel.pointHom (centralEnvelopingMap G) X).range.Normal := by
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  exact @FrobeniusEnvelopingCommutativeGroup.image_normal κ
    (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
    inferInstance inferInstance inferInstance inferInstance
    (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))
    (centralElementaryObject G) (centralElementaryGroup G)
    (centralEnvelopingMap G) (cokernelMap G hG) X

/-- Whole right-invariant algebra inside Gamma(U(P(E))). -/
abbrev centralEnvelopingCokernelAlgebra :=
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  RightInvariantAffine.invariants (centralEnvelopingMap G)

def centralEnvelopingCokernelObject : Over (NaiveOrthogonal.Base (A := κ)) :=
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  RightInvariantAffine.object (centralEnvelopingMap G)

def centralEnvelopingCokernelGroup : GrpObj (centralEnvelopingCokernelObject G) := by
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  exact RightInvariantAffine.group _ (centralEnvelopingMap_image_normal G hG)

def centralEnvelopingCokernelProjection :
    AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G)) ⟶ centralEnvelopingCokernelObject G :=
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  RightInvariantAffine.projection (centralEnvelopingMap G)

include hG in
theorem centralEnvelopingCokernelProjection_isMonHom :
    letI := centralEnvelopingCokernelGroup G hG
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    IsMonHom (centralEnvelopingCokernelProjection G) := by
  letI := centralEnvelopingCokernelGroup G hG
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  exact RightInvariantAffine.projection_isMonHom _ (centralEnvelopingMap_image_normal G hG)

include hG in
/-- The constructed v_E is annihilated as a whole group morphism. -/
theorem centralEnvelopingCokernelProjection_kills :
    letI := centralEnvelopingCokernelGroup G hG
    centralEnvelopingMap G ≫ centralEnvelopingCokernelProjection G = 1 := by
  letI := centralEnvelopingCokernelGroup G hG
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  exact AffineNormalCokernel.kills _ (centralEnvelopingMap_image_normal G hG)

include hG in
/-- Affine group cokernel UP. No cokernel/factor/group hypothesis is supplied.
No assertion about nonaffine receivers or finite type/fppf quotient is made. -/
theorem centralEnvelopingCokernel_universal :
    letI := centralEnvelopingCokernelGroup G hG
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    ∀ (Z : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj Z] [IsAffine Z.left]
      (g : AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
        (centralElementaryGamma G)) ⟶ Z) [IsMonHom g],
      centralEnvelopingMap G ≫ g = 1 →
      ∃! a : centralEnvelopingCokernelObject G ⟶ Z,
        IsMonHom a ∧ centralEnvelopingCokernelProjection G ≫ a = g := by
  letI := centralEnvelopingCokernelGroup G hG
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  intro Z hZ hAffine g hGroup hg
  exact AffineNormalCokernel.universal _ (centralEnvelopingMap_image_normal G hG) Z g hg

include hG in
/-- The inclusion is injective and retains all coproduct and unit coefficients. -/
theorem centralEnvelopingCokernel_coordinates :
    letI := centralEnvelopingCokernelGroup G hG
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    letI := cokernelMap G hG
    letI := AffineFieldFlat.coordinateGroup (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)))
    Function.Injective (centralEnvelopingCokernelAlgebra G).val ∧
    (Algebra.TensorProduct.map (centralEnvelopingCokernelAlgebra G).val
      (centralEnvelopingCokernelAlgebra G).val).comp
        (RightInvariantAffine.comultiplication (centralEnvelopingMap G)
          (centralEnvelopingMap_image_normal G hG)) =
      (RightInvariantAffine.ambientDelta (G := AffineEtaleReduction.affine (A := κ)
        (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)))).comp
          (centralEnvelopingCokernelAlgebra G).val ∧
    RightInvariantAffine.unitAlgebra (centralEnvelopingMap G) =
      (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing
        (AffineEtaleReduction.affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
          (centralElementaryGamma G))))).comp
            (centralEnvelopingCokernelAlgebra G).val := by
    letI := centralEnvelopingCokernelGroup G hG
    letI := cokernelEnvelopingGroup G
    letI := cokernelEnvelopingAffine G
    letI := cokernelMap G hG
    letI := AffineFieldFlat.coordinateGroup (AffineEtaleReduction.affine (A := κ)
      (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G)))
    exact ⟨Subtype.val_injective,RightInvariantAffine.comultiplication_coordinates _
      (centralEnvelopingMap_image_normal G hG),RightInvariantAffine.unitAlgebra_coordinates _⟩

include hG in
/-- P(Q)=0 for the CONSTRUCTED same affine group cokernel,at character level. -/
theorem centralEnvelopingCokernel_characters_zero :
    letI := centralEnvelopingCokernelGroup G hG
    ∀ (f : centralEnvelopingCokernelObject G ⟶ AdditiveGroupScheme.object κ) [IsMonHom f], f = 1 := by
  letI := centralEnvelopingCokernelGroup G hG
  intro f hf
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  letI : IsMonHom (centralEnvelopingCokernelProjection G) :=
    centralEnvelopingCokernelProjection_isMonHom G hG
  have hv : centralEnvelopingMap G ≫
      (centralEnvelopingCokernelProjection G ≫ f) = 1 := by
    rw [← Category.assoc,centralEnvelopingCokernelProjection_kills,MonObj.one_comp]
  have hn : AffineEtaleReduction.affineMap (PrimitiveEnvelopingEvaluation.evaluation κ
        (centralElementaryGamma G)) ≫
      (centralEnvelopingCokernelProjection G ≫ f) = 1 := by
    apply (cancel_epi (ComponentAffine.globalIso (centralElementaryObject G)).hom).mp
    have he : (ComponentAffine.globalIso (centralElementaryObject G)).hom ≫
        (AffineEtaleReduction.affineMap (PrimitiveEnvelopingEvaluation.evaluation κ
          (centralElementaryGamma G)) ≫
            (centralEnvelopingCokernelProjection G ≫ f)) =
        centralEnvelopingMap G ≫
          (centralEnvelopingCokernelProjection G ≫ f) := (Category.assoc _ _ _).symm
    exact (he.trans hv).trans (MonObj.comp_one _).symm
  have hcomp : IsMonHom (centralEnvelopingCokernelProjection G ≫ f) :=
    @CategoryTheory.instIsMonHomComp _ _ _ _ (centralEnvelopingCokernelObject G)
      (AdditiveGroupScheme.object κ) _ _ _ (centralEnvelopingCokernelProjection G) f
      (centralEnvelopingCokernelProjection_isMonHom G hG) inferInstance
  have hz := @PrimitiveEnvelopingCharacterDetection.character_zero κ
    (centralElementaryGamma G) inferInstance inferInstance inferInstance
    (centralElementaryHopf G)
    (centralEnvelopingCokernelProjection G ≫ f) hcomp hn
  letI : IsAffine (AdditiveGroupScheme.object κ).left := inferInstanceAs (IsAffine (Spec _))
  apply RightInvariantAffine.scheme_precomposition_injective (centralEnvelopingMap G)
    (AdditiveGroupScheme.object κ)
  exact hz.trans (MonObj.comp_one _).symm


include hG in
/-- Cokernel is commutative on all scheme tests. -/
theorem centralEnvelopingCokernel_point_comm
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ centralEnvelopingCokernelObject G) :
    letI := centralEnvelopingCokernelGroup G hG
    p*q = q*p := by
  letI := centralEnvelopingCokernelGroup G hG
  letI := cokernelEnvelopingGroup G
  letI := cokernelEnvelopingAffine G
  letI := cokernelMap G hG
  exact AffineNormalCokernel.point_comm _ (centralEnvelopingMap_image_normal G hG)
    (FrobeniusEnvelopingCommutativeGroup.inverse_identity κ
      (PrimitiveFrobeniusCoordinates.Carrier κ (centralElementaryGamma G))
      (PrimitiveFrobeniusCoordinates.frobenius κ (centralElementaryGamma G))) X p q

private def cokernelHopf : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  exact AffineHopf.hopf (k := κ) (centralEnvelopingCokernelAlgebra G)

include hG in
/-- Every primitive of the cokernel coordinates is zero.
No supplied quotient/injection/triangle/primitive-free certificate is an input. -/
theorem centralEnvelopingCokernel_primitives_zero :
    letI := centralEnvelopingCokernelGroup G hG
    ∀ b : @PrimitiveFrobeniusCoordinates.Carrier κ (centralEnvelopingCokernelAlgebra G)
      inferInstance inferInstance (cokernelHopf G hG), b = 0 := by
  letI := centralEnvelopingCokernelGroup G hG
  intro b
  letI : HopfAlgebra κ (centralEnvelopingCokernelAlgebra G) := cokernelHopf G hG
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (centralEnvelopingCokernelAlgebra G)) :=
    centralEnvelopingCokernelGroup G hG
  letI : IsMonHom (show centralEnvelopingCokernelObject G ⟶
      AdditiveGroupScheme.object κ from AffinePrimitiveAdditiveMap.map (k := κ)
        (centralEnvelopingCokernelAlgebra G) b.val) :=
    AffinePrimitiveAdditiveMap.primitive_isMonHom (k := κ)
      (centralEnvelopingCokernelAlgebra G) b.val b.property
  have h := centralEnvelopingCokernel_characters_zero G hG
    (AffinePrimitiveAdditiveMap.map (k := κ) (centralEnvelopingCokernelAlgebra G) b.val)
  apply Subtype.ext
  apply AffinePrimitiveAdditiveMap.map_injective (k := κ) (centralEnvelopingCokernelAlgebra G)
  exact h.trans (PrimitiveEnvelopingCharacterDetection.map_zero _).symm
end LocalDensityMass.AffineCenter
