import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryVerschiebung
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.Unipotence.AffineCoordinateVerschiebung

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance extensionVerschiebungAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance extensionVerschiebungAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance extensionVerschiebungAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance verschSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance verschSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance verschCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance verschOwnReducedScheme : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance verschOwnReducedGamma : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance

local instance (priority := 2000) verschCoordinatePoints
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Group (X ⟶ AffineEtaleReduction.affine (A := κ)
      (L.identityCentralElementaryGamma D m hm)) := CategoryTheory.Hom.group

local instance (priority := 2100) verschCoordinateEndOne :
    OfNat (AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm) ⟶
      AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm)) 1 :=
  ⟨@One.one _ (CategoryTheory.Hom.monoid
    (X := AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm))
    (M := AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm))).toOne⟩

/-- Commutativity transported through both Gamma group maps. -/
theorem identityCentralElementaryGamma_isCommMonObj :
    IsCommMonObj (AffineEtaleReduction.affine (A := κ)
      (L.identityCentralElementaryGamma D m hm)) := by
  exact AffineCenter.centralElementaryGamma_isCommMonObj (L.reducedKernelIdentityObject D m hm)
local instance verschOwnComm : IsCommMonObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) :=
  L.identityCentralElementaryGamma_isCommMonObj D m hm

/-- Entire exponent-two law on the coordinate group. -/
theorem identityCentralElementaryGamma_whole_square :
    (𝟙 (AffineEtaleReduction.affine (A := κ)
      (L.identityCentralElementaryGamma D m hm)))^2 =
      @OfNat.ofNat _ 1 (verschCoordinateEndOne L D m hm) := by
  exact AffineCenter.centralElementaryGamma_whole_square (L.reducedKernelIdentityObject D m hm)

/-- Whole coordinate Verschiebung, with commutativity and reducedness;
no V=0 or group-classification input. -/
def identityCentralVerschiebung : L.identityCentralElementaryGamma D m hm →+*
    L.identityCentralElementaryGamma D m hm := by
  exact AffineCenter.centralVerschiebung (L.reducedKernelIdentityObject D m hm)

theorem identityCentralVerschiebung_frobenius_comp :
    (SymmetricTensorSquareRoot.frobenius (k := κ)
      (R := L.identityCentralElementaryGamma D m hm)).comp
      (L.identityCentralVerschiebung D m hm) =
      (AffineCoordinateVerschiebung.square (k := κ)
        (L.identityCentralElementaryGamma D m hm)).toRingHom := by
  exact AffineCenter.centralVerschiebung_frobenius_comp (L.reducedKernelIdentityObject D m hm)

theorem identityCentralVerschiebung_scalar (c : κ) :
    L.identityCentralVerschiebung D m hm (algebraMap κ _ c) =
      algebraMap κ _ ((frobeniusEquiv κ 2).symm c) := by
  exact AffineCenter.centralVerschiebung_scalar (L.reducedKernelIdentityObject D m hm) c

/-- Entire inverse-Frobenius augmentation equality, not only a primitive or point law. -/
theorem identityCentralVerschiebung_eq_augmentation :
    L.identityCentralVerschiebung D m hm =
      (algebraMap κ (L.identityCentralElementaryGamma D m hm)).comp
        ((frobeniusEquiv κ 2).symm.toRingHom.comp
          (AffineEtaleReduction.counit (A := κ)
            (L.identityCentralElementaryGamma D m hm)).toRingHom) := by
  exact AffineCenter.centralVerschiebung_eq_augmentation (L.reducedKernelIdentityObject D m hm)

theorem identityCentralVerschiebung_augmentation_kernel
    (r : L.identityCentralElementaryGamma D m hm)
    (hr : AffineEtaleReduction.counit (A := κ) (L.identityCentralElementaryGamma D m hm) r = 0) :
    L.identityCentralVerschiebung D m hm r = 0 := by
  exact AffineCenter.centralVerschiebung_augmentation_kernel (L.reducedKernelIdentityObject D m hm) r hr

/-- Relative scheme map to same E, through Gamma inverse. -/
def identityCentralVerschiebungMap :
    AffineCoordinateVerschiebung.twist (k := κ) (L.identityCentralElementaryGamma D m hm) ⟶
      L.identityCentralElementaryObject D m hm := by
  exact AffineCenter.centralVerschiebungMap (L.reducedKernelIdentityObject D m hm)

theorem identityCentralVerschiebungMap_eq_one :
    L.identityCentralVerschiebungMap D m hm = 1 := by
  exact AffineCenter.centralVerschiebungMap_eq_one (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
