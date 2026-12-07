import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryVerschiebungHereditary
import LocalDensityMass.Foundations.Unipotence.AffineVerschiebungNaturality
import LocalDensityMass.Foundations.Unipotence.IdentityCentralVerschiebung
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityCentralPrimitiveWholeKernel

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance extensionVerschiebungHereditaryAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance extensionVerschiebungHereditaryAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance extensionVerschiebungHereditaryAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance hereditarySourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance hereditarySourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance hereditarySourceFT : LocallyOfFiniteType
    (L.identityCentralElementaryObject D m hm).hom :=
  (L.identityCentralElementary_geometry D m hm).2.1
local instance hereditarySourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance hereditarySourceComm : IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementary_isCommMonObj D m hm
local instance hereditaryCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance hereditaryCoordinateComm : IsCommMonObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) :=
  L.identityCentralElementaryGamma_isCommMonObj D m hm
local instance hereditarySourceReduced : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance hereditaryCoordinateReduced : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance

variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N] [IsAffine N.left]
  (j : N ⟶ L.identityCentralElementaryObject D m hm)
  [IsMonHom j] [IsClosedImmersion j.left]
local instance hereditarySubgroupCoordinates : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N

include j

/-- Zero V on E descends to every closed subgroup, including its
whole nonreduced kernels and intersections. No V/N-reduced hypothesis. -/
theorem identityCentralClosedSubgroup_v_value (s : NaiveOrthogonal.globalRing N) :
    AffineVerschiebungNaturality.value (k := κ) (NaiveOrthogonal.globalRing N) s =
      algebraMap κ (NaiveOrthogonal.globalRing N)
        ((frobeniusEquiv κ 2).symm (AffineEtaleReduction.counit (A := κ)
          (NaiveOrthogonal.globalRing N) s)) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_V_value κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc s

/-- The canonical whole diagonal on this subgroup therefore is a whole ring
map, with the correct inverse-Frobenius scalar structure. -/
def identityCentralClosedSubgroupV : NaiveOrthogonal.globalRing N →+* NaiveOrthogonal.globalRing N:= by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupV κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

theorem identityCentralClosedSubgroupV_apply (s : NaiveOrthogonal.globalRing N) :
    L.identityCentralClosedSubgroupV D m hm j s =
      AffineVerschiebungNaturality.value (k := κ) (NaiveOrthogonal.globalRing N) s := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupV_apply κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc s

theorem identityCentralClosedSubgroupV_augmentation_kernel
    (s : NaiveOrthogonal.globalRing N)
    (hs : AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N) s = 0) :
    L.identityCentralClosedSubgroupV D m hm j s = 0 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupV_augmentation_kernel κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc s hs

theorem identityCentralClosedSubgroupV_eq_augmentation :
    L.identityCentralClosedSubgroupV D m hm j =
      (algebraMap κ (NaiveOrthogonal.globalRing N)).comp
        ((frobeniusEquiv κ 2).symm.toRingHom.comp
          (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N)).toRingHom) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupV_eq_augmentation κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

theorem identityCentralClosedSubgroupV_scalar (c : κ) :
    L.identityCentralClosedSubgroupV D m hm j (algebraMap κ (NaiveOrthogonal.globalRing N) c) =
      algebraMap κ (NaiveOrthogonal.globalRing N) ((frobeniusEquiv κ 2).symm c) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupV_scalar κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc c

def identityCentralClosedSubgroupVCoordinateMap :
    AffineCoordinateVerschiebung.twist (k := κ) (NaiveOrthogonal.globalRing N) ⟶
      AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N) := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupVCoordinateMap κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

/-- The entire morphism from the inverse-Frobenius twist is the unit;
every receiving scheme and every nilpotent test is retained. -/
theorem identityCentralClosedSubgroupVCoordinateMap_eq_one :
    L.identityCentralClosedSubgroupVCoordinateMap D m hm j = 1 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupVCoordinateMap_eq_one κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

def identityCentralClosedSubgroupVMap :
    AffineCoordinateVerschiebung.twist (k := κ) (NaiveOrthogonal.globalRing N) ⟶ N := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupVMap κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

theorem identityCentralClosedSubgroupVMap_eq_one :
    L.identityCentralClosedSubgroupVMap D m hm j = 1 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupVMap_eq_one κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc

omit [IsAffine N.left] in
/-- Closedness supplies affineness for the complete ring/scheme result. -/
theorem identityCentralClosedSubgroup_v_whole :
    letI : IsAffine N.left := isAffine_of_isAffineHom j.left
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing N)) :=
      AffineFieldFlat.coordinateGroup N
    (∀ s : NaiveOrthogonal.globalRing N,
      L.identityCentralClosedSubgroupV D m hm j s =
        algebraMap κ (NaiveOrthogonal.globalRing N) ((frobeniusEquiv κ 2).symm
          (AffineEtaleReduction.counit (A := κ) (NaiveOrthogonal.globalRing N) s))) ∧
      L.identityCentralClosedSubgroupVMap D m hm j = 1 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_V_whole κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc

omit N [GrpObj N] [IsAffine N.left] j [IsMonHom j] [IsClosedImmersion j.left] in
/-- The first primitive's whole kernel is a concrete instance of heredity;
no nonzero/smooth/reduced/connected-kernel hypothesis is supplied. -/
theorem identityCentralPrimitiveWholeKernel_v_value
    (r : L.identityCentralPrimitives D m hm) :
    let f := L.identityCentralPrimitiveMap D m hm r.1
    letI : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
    letI : IsMonHom f := L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2
    letI : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
    letI : IsAffine (GroupSchemeKernel.object f).left := (GroupSchemeKernel.geometry f).1
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing (GroupSchemeKernel.object f))) :=
      AffineFieldFlat.coordinateGroup _
    letI : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
    letI : IsClosedImmersion (GroupSchemeKernel.inclusion f).left := GroupSchemeKernel.inclusion_closed f
    ∀ s : NaiveOrthogonal.globalRing (GroupSchemeKernel.object f),
      L.identityCentralClosedSubgroupV D m hm (GroupSchemeKernel.inclusion f) s =
        algebraMap κ (NaiveOrthogonal.globalRing (GroupSchemeKernel.object f))
          ((frobeniusEquiv κ 2).symm (AffineEtaleReduction.counit (A := κ)
            (NaiveOrthogonal.globalRing (GroupSchemeKernel.object f)) s)) := by
  let f := L.identityCentralPrimitiveMap D m hm r.1
  letI : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
  letI : IsMonHom f := L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2
  letI : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
  letI : IsAffine (GroupSchemeKernel.object f).left := (GroupSchemeKernel.geometry f).1
  letI : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
  letI : IsClosedImmersion (GroupSchemeKernel.inclusion f).left := GroupSchemeKernel.inclusion_closed f
  dsimp only
  intro s
  exact L.identityCentralClosedSubgroup_v_value D m hm (GroupSchemeKernel.inclusion f) s

end LocalDensityMass.BasedLattice
