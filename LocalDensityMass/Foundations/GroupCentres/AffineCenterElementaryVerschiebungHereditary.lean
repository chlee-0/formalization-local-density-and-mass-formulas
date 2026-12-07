import LocalDensityMass.Foundations.Unipotence.AffineVerschiebungNaturality
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryVerschiebung

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineVerschiebungNaturality
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- A monic group map reflects commutativity on all scheme tests. -/
theorem commutative_of_mono {X Y : Over (NaiveOrthogonal.Base (A := k))}
    [GrpObj X] [GrpObj Y] [IsCommMonObj Y] (j : X ⟶ Y) [Mono j] [IsMonHom j] :
    IsCommMonObj X := by
  apply (isCommMonObj_iff_isMulCommutative X).mpr
  intro T
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono j).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]

end LocalDensityMass.AffineVerschiebungNaturality
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance hereditarySourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance hereditarySourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance hereditarySourceFT : LocallyOfFiniteType
    (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance hereditarySourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance hereditarySourceComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance hereditaryCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance hereditaryCoordinateComm : IsCommMonObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) :=
  centralElementaryGamma_isCommMonObj G
local instance hereditarySourceReduced : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance hereditaryCoordinateReduced : _root_.IsReduced
    (centralElementaryGamma G) := inferInstance

variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N] [IsAffine N.left]
  (j : N ⟶ centralElementaryObject G)
  [IsMonHom j] [IsClosedImmersion j.left]
local instance hereditarySubgroupCoordinates : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N

include j

/-- Zero V on E descends to every closed subgroup, including its
whole nonreduced kernels and intersections. No V/N-reduced hypothesis. -/
theorem centralClosedSubgroup_V_value (s : NaiveOrthogonal.globalRing N) :
    AffineVerschiebungNaturality.value (k := κ) (NaiveOrthogonal.globalRing N) s =
      algebraMap κ (NaiveOrthogonal.globalRing N)
        ((frobeniusEquiv κ 2).symm (AffineEtaleReduction.counit (A := κ)
          (NaiveOrthogonal.globalRing N) s)) := by
  letI : IsMonHom (AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback j)) :=
    AffineFieldFlat.coordinate_isMonHom j
  exact AffineVerschiebungNaturality.quotient_value_eq_augmentation
    (centralElementaryGamma G)
    (centralElementaryGamma_whole_square G)
    (NaiveOrthogonal.globalPullback j)
    (j.left.app_surjective ⊤ (isAffineOpen_top (centralElementaryObject G).left)) s

/-- The canonical whole diagonal on this subgroup therefore is a whole ring
map, with the correct inverse-Frobenius scalar structure. -/
def centralClosedSubgroupV : NaiveOrthogonal.globalRing N →+* NaiveOrthogonal.globalRing N where
  toFun := AffineVerschiebungNaturality.value (k := κ) (NaiveOrthogonal.globalRing N)
  map_zero' := by rw [centralClosedSubgroup_V_value G j]; simp
  map_one' := by rw [centralClosedSubgroup_V_value G j]; simp
  map_mul' s t := by
    rw [centralClosedSubgroup_V_value G j,
      centralClosedSubgroup_V_value G j,
      centralClosedSubgroup_V_value G j]
    simp only [map_mul]
  map_add' s t := by
    rw [centralClosedSubgroup_V_value G j,
      centralClosedSubgroup_V_value G j,
      centralClosedSubgroup_V_value G j]
    simp only [map_add]

theorem centralClosedSubgroupV_apply (s : NaiveOrthogonal.globalRing N) :
    centralClosedSubgroupV G j s =
      AffineVerschiebungNaturality.value (k := κ) (NaiveOrthogonal.globalRing N) s :=
  rfl

theorem centralClosedSubgroupV_augmentation_kernel
    (s : NaiveOrthogonal.globalRing N)
    (hs : AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N) s = 0) :
    centralClosedSubgroupV G j s = 0 := by
  rw [centralClosedSubgroupV_apply G j,
    centralClosedSubgroup_V_value G j,hs,map_zero,map_zero]

theorem centralClosedSubgroupV_eq_augmentation :
    centralClosedSubgroupV G j =
      (algebraMap κ (NaiveOrthogonal.globalRing N)).comp
        ((frobeniusEquiv κ 2).symm.toRingHom.comp
          (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N)).toRingHom) :=
  RingHom.ext (centralClosedSubgroup_V_value G j)

theorem centralClosedSubgroupV_scalar (c : κ) :
    centralClosedSubgroupV G j (algebraMap κ (NaiveOrthogonal.globalRing N) c) =
      algebraMap κ (NaiveOrthogonal.globalRing N) ((frobeniusEquiv κ 2).symm c) := by
  rw [centralClosedSubgroupV_eq_augmentation G j]
  change algebraMap κ (NaiveOrthogonal.globalRing N) ((frobeniusEquiv κ 2).symm
    (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N)
      (algebraMap κ (NaiveOrthogonal.globalRing N) c))) = _
  rw [AlgHom.commutes]
  rfl

def centralClosedSubgroupVCoordinateMap :
    AffineCoordinateVerschiebung.twist (k := κ) (NaiveOrthogonal.globalRing N) ⟶
      AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (centralClosedSubgroupV G j))) (by
    change Spec.map (CommRingCat.ofHom (centralClosedSubgroupV G j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap κ (NaiveOrthogonal.globalRing N))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext c
    exact centralClosedSubgroupV_scalar G j c)

/-- The entire morphism from the inverse-Frobenius twist is the unit;
every receiving scheme and every nilpotent test is retained. -/
theorem centralClosedSubgroupVCoordinateMap_eq_one :
    centralClosedSubgroupVCoordinateMap G j = 1 := by
  let R := NaiveOrthogonal.globalRing N
  let g : AffineCoordinateVerschiebung.twist (k := κ) R ⟶ AffineEtaleReduction.affine (A := κ) κ :=
    Over.homMk (AffineCoordinateVerschiebung.twist (k := κ) R).hom (by simp [AffineEtaleReduction.affine])
  have hu : g ≫ (1 : AffineEtaleReduction.affine (A := κ) κ ⟶ AffineEtaleReduction.affine (A := κ) R) =
      (1 : AffineCoordinateVerschiebung.twist (k := κ) R ⟶ AffineEtaleReduction.affine (A := κ) R) :=
    MonObj.comp_one g
  rw [← hu]
  apply Over.OverMorphism.ext
  have hi := congrArg (fun x : AffineEtaleReduction.affine (A := κ) κ ⟶
      AffineEtaleReduction.affine (A := κ) R => x.left)
    (AffineEtaleReduction.affineMap_coordinates R (1 : AffineEtaleReduction.affine (A := κ) κ ⟶
      AffineEtaleReduction.affine (A := κ) R))
  change Spec.map (CommRingCat.ofHom (centralClosedSubgroupV G j)) =
    (AffineCoordinateVerschiebung.twist (k := κ) R).hom ≫
      (1 : AffineEtaleReduction.affine (A := κ) κ ⟶ AffineEtaleReduction.affine (A := κ) R).left
  rw [← hi]
  change Spec.map (CommRingCat.ofHom (centralClosedSubgroupV G j)) =
    Spec.map (CommRingCat.ofHom ((algebraMap κ R).comp (frobeniusEquiv κ 2).symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := κ) R).toRingHom)
  rw [← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (centralClosedSubgroupV_eq_augmentation G j)

def centralClosedSubgroupVMap :
    AffineCoordinateVerschiebung.twist (k := κ) (NaiveOrthogonal.globalRing N) ⟶ N :=
  centralClosedSubgroupVCoordinateMap G j ≫ (ComponentAffine.globalIso N).inv

theorem centralClosedSubgroupVMap_eq_one :
    centralClosedSubgroupVMap G j = 1 := by
  letI : IsMonHom (ComponentAffine.globalIso N).hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom (ComponentAffine.globalIso N).inv := CategoryTheory.instIsMonHomInvOfHom _
  rw [centralClosedSubgroupVMap,
    centralClosedSubgroupVCoordinateMap_eq_one G j,MonObj.one_comp]

omit [IsAffine N.left] in
/-- Closedness supplies affineness for the complete ring/scheme result. -/
theorem centralClosedSubgroup_V_whole :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    (∀ s : NaiveOrthogonal.globalRing N,
      centralClosedSubgroupV G j s =
        algebraMap κ (NaiveOrthogonal.globalRing N) ((frobeniusEquiv κ 2).symm
          (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N) s))) ∧
      centralClosedSubgroupVMap G j = 1 := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  exact ⟨centralClosedSubgroup_V_value G j,
    centralClosedSubgroupVMap_eq_one G j⟩

end LocalDensityMass.AffineCenter
