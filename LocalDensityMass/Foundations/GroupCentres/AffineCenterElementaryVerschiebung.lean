import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf
import LocalDensityMass.Foundations.Unipotence.AffineCoordinateVerschiebung

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance verschSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance verschSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance verschCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance verschOwnReducedScheme : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance verschOwnReducedGamma : _root_.IsReduced
    (centralElementaryGamma G) := inferInstance

local instance (priority := 2000) verschCoordinatePoints
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group (X ⟶ AffineEtaleReduction.affine (A := κ)
      (centralElementaryGamma G)) := CategoryTheory.Hom.group

local instance (priority := 2100) verschCoordinateEndOne :
    OfNat (AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G) ⟶
      AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G)) 1 :=
  ⟨@One.one _ (CategoryTheory.Hom.monoid
    (X := AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G))
    (M := AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G))).toOne⟩

/-- Commutativity transported through both Gamma group maps. -/
theorem centralElementaryGamma_isCommMonObj :
    IsCommMonObj (AffineEtaleReduction.affine (A := κ)
      (centralElementaryGamma G)) := by
  letI := centralElementary_isCommMonObj G
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom e.inv := (centralElementaryGamma_group_iso G).2
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono e.inv).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]
local instance verschOwnComm : IsCommMonObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) :=
  centralElementaryGamma_isCommMonObj G

/-- Entire exponent-two law on the coordinate group. -/
theorem centralElementaryGamma_whole_square :
    (𝟙 (AffineEtaleReduction.affine (A := κ)
      (centralElementaryGamma G)))^2 =
      @OfNat.ofNat _ 1 (verschCoordinateEndOne G) := by
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom e.inv := (centralElementaryGamma_group_iso G).2
  apply (cancel_mono e.inv).mp
  rw [MonObj.pow_comp,MonObj.one_comp,Category.id_comp]
  exact centralElementary_points_square G _ _

/-- Whole coordinate Verschiebung, with commutativity and reducedness;
no V=0 or group-classification input. -/
def centralVerschiebung : centralElementaryGamma G →+*
    centralElementaryGamma G :=
  AffineCoordinateVerschiebung.map (k := κ) _

theorem centralVerschiebung_frobenius_comp :
    (SymmetricTensorSquareRoot.frobenius (k := κ)
      (R := centralElementaryGamma G)).comp
      (centralVerschiebung G) =
      (AffineCoordinateVerschiebung.square (k := κ)
        (centralElementaryGamma G)).toRingHom :=
  AffineCoordinateVerschiebung.frobenius_comp (k := κ) _

theorem centralVerschiebung_scalar (c : κ) :
    centralVerschiebung G (algebraMap κ _ c) =
      algebraMap κ _ ((frobeniusEquiv κ 2).symm c) :=
  AffineCoordinateVerschiebung.map_scalar (k := κ) _ c

/-- Entire inverse-Frobenius augmentation equality, not only a primitive or point law. -/
theorem centralVerschiebung_eq_augmentation :
    centralVerschiebung G =
      (algebraMap κ (centralElementaryGamma G)).comp
        ((frobeniusEquiv κ 2).symm.toRingHom.comp
          (AffineEtaleReduction.counit (A := κ)
            (centralElementaryGamma G)).toRingHom) :=
  AffineCoordinateVerschiebung.map_eq_augmentation (k := κ) _
    (centralElementaryGamma_whole_square G)

theorem centralVerschiebung_augmentation_kernel
    (r : centralElementaryGamma G)
    (hr : AffineEtaleReduction.counit (A := κ) (centralElementaryGamma G) r = 0) :
    centralVerschiebung G r = 0 := by
  rw [centralVerschiebung_eq_augmentation G]
  change algebraMap κ (centralElementaryGamma G)
    ((frobeniusEquiv κ 2).symm (AffineEtaleReduction.counit (A := κ)
      (centralElementaryGamma G) r)) = 0
  rw [hr,map_zero,map_zero]

/-- Relative scheme map to same constructed E, through Gamma inverse. -/
def centralVerschiebungMap :
    AffineCoordinateVerschiebung.twist (k := κ) (centralElementaryGamma G) ⟶
      centralElementaryObject G :=
  AffineCoordinateVerschiebung.relativeMap (k := κ) _ ≫
    (ComponentAffine.globalIso (centralElementaryObject G)).inv

theorem centralVerschiebungMap_eq_one :
    centralVerschiebungMap G = 1 := by
  letI : IsMonHom (ComponentAffine.globalIso (centralElementaryObject G)).inv :=
    (centralElementaryGamma_group_iso G).2
  rw [centralVerschiebungMap,
    AffineCoordinateVerschiebung.relativeMap_eq_one _
      (centralElementaryGamma_whole_square G),MonObj.one_comp]

end LocalDensityMass.AffineCenter
