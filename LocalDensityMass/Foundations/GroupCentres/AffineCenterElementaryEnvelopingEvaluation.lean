import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveEnvelopingEvaluation
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacterClosed
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementarySkewModule

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : CategoryTheory.Over (NaiveOrthogonal.Base (A := κ))) [CategoryTheory.GrpObj G]
  [AlgebraicGeometry.IsAffine G.left] [AlgebraicGeometry.LocallyOfFiniteType G.hom]

variable (hG : SchemeLinear.IsUnipotent G)

local instance envelopingGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance envelopingAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance envelopingFT : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance envelopingComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance envelopingGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance envelopingReduced : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2

local instance envelopingHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance envelopingGammaAlgebra : Algebra κ (centralElementaryGamma G) :=
  (centralElementaryHopf G).toHopfAlgebraStruct.toBialgebra.toAlgebra
local instance envelopingCoordinate : GrpObj (affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _

local instance schemeEnvelopingCoordinate : GrpObj
    (@affine κ inferInstance (centralElementaryGamma G) inferInstance
      (NaiveOrthogonal.globalAlgebra (centralElementaryObject G))) :=
  AffineFieldFlat.coordinateGroup _

/-- The canonical evaluation on same constructed primitive module. -/
def centralEnvelopingEvaluation :
    PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G) →ₐ[κ]
      centralElementaryGamma G :=
  PrimitiveEnvelopingEvaluation.evaluation κ _

/-- Canonical v_E into U(P(E)); no duality, FG or embedding certificate is an input. -/
def centralEnvelopingMap : centralElementaryObject G ⟶
    affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G)) :=
  (ComponentAffine.globalIso (centralElementaryObject G)).hom ≫
    PrimitiveEnvelopingEvaluation.affineMap κ _

theorem centralEnvelopingEvaluation_generator
    (r : centralPrimitives G) :
    centralEnvelopingEvaluation G
      (FrobeniusEnvelopingAlgebra.generator κ _ (centralPrimitiveFrobenius G) r) = r :=
  PrimitiveEnvelopingEvaluation.evaluation_generator κ _ r

include hG in
/-- Finite characters supply entire canonical evaluation surjectivity. -/
theorem centralEnvelopingEvaluation_surjective :
    Function.Surjective (centralEnvelopingEvaluation G) := by
  obtain ⟨cs,hgroup,hclosed,hsurj,hgen⟩ :=
    central_exists_character_closed_embedding_generation G hG
  let r : Fin cs.length → centralPrimitives G := fun i =>
    ⟨CharacterImageClosed.values cs i,(AffineHopf.primitive_iff _ _).mpr
      (CharacterImageClosed.values_comul cs i)⟩
  exact PrimitiveEnvelopingEvaluation.evaluation_surjective κ _ r hgen

include hG in
/-- Both group diagrams and CLOSED immersion for same v_E.
PBW/evaluation injectivity,skew finite generation and classification remain separate. -/
theorem centralEnvelopingMap_group_closed :
    letI envelopingTarget : GrpObj (affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G))) :=
      FrobeniusEnvelopingGroup.group κ (centralPrimitives G)
        (centralPrimitiveFrobenius G);
    IsMonHom (centralEnvelopingMap G) ∧
      IsClosedImmersion (centralEnvelopingMap G).left := by
  letI envelopingTarget : GrpObj (affine (A := κ) (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ
      (centralElementaryGamma G))) :=
    FrobeniusEnvelopingGroup.group κ (centralPrimitives G)
      (centralPrimitiveFrobenius G)
  letI evalHom : IsMonHom (PrimitiveEnvelopingEvaluation.affineMap κ
    (centralElementaryGamma G)) :=
      PrimitiveEnvelopingEvaluation.affineMap_isMonHom κ _
        (centralElementaryGamma_comul G)
        (centralElementaryGamma_counit G)
  constructor
  · have isoHom := (centralElementaryGamma_group_iso G).1
    let e := ComponentAffine.globalIso (centralElementaryObject G)
    let f := PrimitiveEnvelopingEvaluation.affineMap κ (centralElementaryGamma G)
    change IsMonHom (e.hom ≫ f)
    constructor
    · dsimp only [autoParam]
      exact (Category.assoc (η[centralElementaryObject G]) e.hom f).symm.trans
        ((congrArg (fun q => q ≫ f) isoHom.one_hom).trans evalHom.one_hom)
    · dsimp only [autoParam]
      calc
        μ[centralElementaryObject G] ≫ (e.hom ≫ f) =
            (μ[centralElementaryObject G] ≫ e.hom) ≫ f :=
          (Category.assoc _ _ _).symm
        _ = ((e.hom ⊗ₘ e.hom) ≫ μ[affine (A := κ) (centralElementaryGamma G)]) ≫ f :=
          congrArg (fun q => q ≫ f) isoHom.mul_hom
        _ = (e.hom ⊗ₘ e.hom) ≫ (μ[affine (A := κ) (centralElementaryGamma G)] ≫ f) :=
          Category.assoc _ _ _
        _ = (e.hom ⊗ₘ e.hom) ≫ ((f ⊗ₘ f) ≫ μ[affine (A := κ)
            (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))]) :=
          congrArg (fun q => (e.hom ⊗ₘ e.hom) ≫ q) evalHom.mul_hom
        _ = ((e.hom ⊗ₘ e.hom) ≫ (f ⊗ₘ f)) ≫ μ[affine (A := κ)
            (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))] :=
          (Category.assoc _ _ _).symm
        _ = ((e.hom ≫ f) ⊗ₘ (e.hom ≫ f)) ≫ μ[affine (A := κ)
            (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))] :=
          congrArg (fun q => q ≫ μ[affine (A := κ)
            (PrimitiveEnvelopingEvaluation.CoordinateAlgebra κ (centralElementaryGamma G))])
            (tensorHom_comp_tensorHom e.hom e.hom f f)
  · letI : IsClosedImmersion (PrimitiveEnvelopingEvaluation.affineMap κ
      (centralElementaryGamma G)).left :=
      IsClosedImmersion.spec_of_surjective _ (centralEnvelopingEvaluation_surjective G hG)
    unfold centralEnvelopingMap
    change IsClosedImmersion ((ComponentAffine.globalIso
      (centralElementaryObject G)).hom.left ≫ _)
    infer_instance
end LocalDensityMass.AffineCenter
