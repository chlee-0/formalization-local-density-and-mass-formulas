import LocalDensityMass.Foundations.FlatDescent.AffineGaExtensionDescent
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Relative coordinates for an affine extension,over same Spec R.
The R algebra and its tower are constructed from the projection.
No alternate coordinate,projection,faithful-flatness or group hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineExtensionCoordinates
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left]
  (f : Y ⟶ affine (A := k) R)

/-- Γ-Spec inverse followed by the same projection fixes every coefficient. -/
def coefficientMap : R →ₐ[k] NaiveOrthogonal.globalRing Y :=
  coordinates R ((ComponentAffine.globalIso Y).inv ≫ f)

def algebra : Algebra R (NaiveOrthogonal.globalRing Y) := (coefficientMap R f).toAlgebra

def tower : letI := algebra R f
    IsScalarTower k R (NaiveOrthogonal.globalRing Y) := by
  letI := algebra R f
  exact IsScalarTower.of_algHom (coefficientMap R f)

theorem projection_eq :
    letI := algebra R f
    letI := tower R f
    AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y) =
      (ComponentAffine.globalIso Y).inv ≫ f := by
  letI := algebra R f
  letI := tower R f
  have h : IsScalarTower.toAlgHom k R (NaiveOrthogonal.globalRing Y) = coefficientMap R f := by
    ext r
    rfl
  rw [AffineGaExtensionDescent.projection,h,coefficientMap,affineMap_coordinates]

theorem projection_triangle :
    letI := algebra R f
    letI := tower R f
    (ComponentAffine.globalIso Y).hom ≫
      AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y) = f := by
  letI := algebra R f
  letI := tower R f
  rw [projection_eq,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

/-- Same Γ(f) faithful flatness becomes relative Module.FaithfullyFlat. -/
theorem faithfullyFlat
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    letI := algebra R f
    letI := tower R f
    Module.FaithfullyFlat R (NaiveOrthogonal.globalRing Y) := by
  letI := algebra R f
  letI := tower R f
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f.left).mpr hff
  letI := hf
  letI := hs
  have hp : Flat (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y)).left ∧
      Surjective (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y)).left := by
    rw [projection_eq]
    change Flat ((ComponentAffine.globalIso Y).inv.left ≫ f.left) ∧
      Surjective ((ComponentAffine.globalIso Y).inv.left ≫ f.left)
    exact ⟨inferInstance,inferInstance⟩
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (NaiveOrthogonal.globalRing Y)))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (NaiveOrthogonal.globalRing Y)))) at hp
  exact (RingHom.faithfullyFlat_algebraMap_iff).mp ((flat_and_surjective_SpecMap_iff _).mp hp)

variable {X : Over (NaiveOrthogonal.Base (A := k))} [IsAffine X.left]
  (q : X ⟶ Y)
/-- Postcomposition by the Γ-Spec iso retains Γ faithful flatness. -/
theorem quotient_faithfullyFlat
    (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat) :
    (NaiveOrthogonal.globalPullback (q ≫ (ComponentAffine.globalIso Y).hom)).toRingHom.FaithfullyFlat := by
  obtain ⟨hf,hs⟩ := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q.left).mpr hff
  letI := hf
  letI := hs
  have hf' : Flat (q ≫ (ComponentAffine.globalIso Y).hom).left := by
    change Flat (q.left ≫ (ComponentAffine.globalIso Y).hom.left)
    infer_instance
  have hs' : Surjective (q ≫ (ComponentAffine.globalIso Y).hom).left := by
    change Surjective (q.left ≫ (ComponentAffine.globalIso Y).hom.left)
    infer_instance
  letI : IsAffine (affine (A := k) (NaiveOrthogonal.globalRing Y)).left :=
    inferInstanceAs (IsAffine (Spec (NaiveOrthogonal.globalRing Y)))
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp ⟨hf',hs'⟩

variable (Y) [GrpObj Y]
def group : GrpObj (affine (A := k) (NaiveOrthogonal.globalRing Y)) :=
  GrpObj.ofIso (ComponentAffine.globalIso Y)

theorem hom_isMonHom : letI := group Y
    IsMonHom (ComponentAffine.globalIso Y).hom := by
  letI := group Y
  exact CategoryTheory.isMonHom_ofIso (ComponentAffine.globalIso Y)

theorem inv_isMonHom : letI := group Y
    IsMonHom (ComponentAffine.globalIso Y).inv := by
  letI := group Y
  letI := hom_isMonHom Y
  exact CategoryTheory.instIsMonHomInvOfHom _

theorem commutative [IsCommMonObj Y] : letI := group Y
    IsCommMonObj (affine (A := k) (NaiveOrthogonal.globalRing Y)) := by
  letI := group Y
  letI := inv_isMonHom Y
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono (ComponentAffine.globalIso Y).inv).mp
  rw [MonObj.mul_comp,MonObj.mul_comp,mul_comm]

variable {Y}
  [GrpObj (affine (A := k) R)] [IsMonHom f]
theorem projection_isMonHom :
    letI := algebra R f
    letI := tower R f
    letI := group Y
    IsMonHom (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y)) := by
  letI := algebra R f
  letI := tower R f
  letI := group Y
  letI := inv_isMonHom Y
  rw [projection_eq]
  exact CategoryTheory.instIsMonHomComp _ _

local instance coordinateGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
variable (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[affine (A := k) R])
include hk in
/-- Both arrows and the whole lower Ga kernel are transported, not replaced. -/
theorem kernel_isPullback :
    letI := algebra R f
    letI := tower R f
    letI := group Y
    IsPullback (i ≫ (ComponentAffine.globalIso Y).hom) (toUnit _)
      (AffineGaExtensionDescent.projection (k := k) R (NaiveOrthogonal.globalRing Y))
      η[affine (A := k) R] := by
  letI := algebra R f
  letI := tower R f
  letI := group Y
  exact hk.of_iso (Iso.refl _) (ComponentAffine.globalIso Y) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [projection_triangle]) (by simp)
end LocalDensityMass.AffineExtensionCoordinates
