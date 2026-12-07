import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineExtensionTarget
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageScheme
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineExtensionCoordinates
import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionWitt
import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionComparison

/-! The same affine extension constructs its Witt map and
lower kernel triangle via its Gamma-Spec group/action/projection squares. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineExtensionWitt
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
local instance ownGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k
local instance ownWitt : GrpObj (WittTwo.object k) := WittTwo.groupObject k
variable {Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine Y.left] [GrpObj Y] [IsCommMonObj Y]

theorem ga (f : Y ⟶ AdditiveGroupScheme.object k) [IsMonHom f]
    (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i]
    (hk : IsPullback i (toUnit _) f η[AdditiveGroupScheme.object k])
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    ∃ w : Y ⟶ WittTwo.object k, IsMonHom w ∧ i ≫ w = WittTwo.inclusion k := by
  letI := AffineExtensionCoordinates.algebra (AdditiveGroupScheme.Ring k) f
  letI := AffineExtensionCoordinates.tower (AdditiveGroupScheme.Ring k) f
  letI : Module.FaithfullyFlat (AdditiveGroupScheme.Ring k) (NaiveOrthogonal.globalRing Y) :=
    AffineExtensionCoordinates.faithfullyFlat (AdditiveGroupScheme.Ring k) f hff
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing Y)) :=
    AffineExtensionCoordinates.group Y
  letI := AffineExtensionCoordinates.hom_isMonHom Y
  letI := AffineExtensionCoordinates.commutative Y
  letI := AffineExtensionCoordinates.projection_isMonHom (AdditiveGroupScheme.Ring k) f
  have hk' := AffineExtensionCoordinates.kernel_isPullback (AdditiveGroupScheme.Ring k) f i hk
  obtain ⟨a,b,_,_,hw,hi,_⟩ := GaQuotientExtensionWitt.exists_witt_pullback
    (NaiveOrthogonal.globalRing Y) (i ≫ (ComponentAffine.globalIso Y).hom) hk'
  let w := GaQuotientExtensionComparison.comparison (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' ≫ PolynomialCocycleExtension.wittMap k a b
  letI : IsMonHom w := hw
  exact ⟨(ComponentAffine.globalIso Y).hom ≫ w, inferInstance, by simpa only [Category.assoc] using hi⟩

variable (H : Over (NaiveOrthogonal.Base (A := k))) [GrpObj H] [IsFinite H.hom]
local instance finiteAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance finiteGroup : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H

theorem finite (jH : H ⟶ AdditiveGroupScheme.object k) [IsClosedImmersion jH.left] [IsMonHom jH]
    (f : Y ⟶ AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing H)) [IsMonHom f]
    (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i]
    (hk : IsPullback i (toUnit _) f η[AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing H)])
    (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat) :
    ∃ w : Y ⟶ WittTwo.object k, IsMonHom w ∧ i ≫ w = WittTwo.inclusion k := by
  letI := AffineExtensionCoordinates.algebra (NaiveOrthogonal.globalRing H) f
  letI := AffineExtensionCoordinates.tower (NaiveOrthogonal.globalRing H) f
  letI : Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) (NaiveOrthogonal.globalRing Y) :=
    AffineExtensionCoordinates.faithfullyFlat (NaiveOrthogonal.globalRing H) f hff
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing Y)) :=
    AffineExtensionCoordinates.group Y
  letI := AffineExtensionCoordinates.hom_isMonHom Y
  letI := AffineExtensionCoordinates.commutative Y
  letI := AffineExtensionCoordinates.projection_isMonHom (NaiveOrthogonal.globalRing H) f
  have hk' := AffineExtensionCoordinates.kernel_isPullback (NaiveOrthogonal.globalRing H) f i hk
  obtain ⟨a,b,_,_,hw,hi,_⟩ := FiniteGaExtensionComparison.exists_witt_pullback H jH
    (NaiveOrthogonal.globalRing Y) (i ≫ (ComponentAffine.globalIso Y).hom) hk'
  let w := FiniteGaExtensionComparison.comparison H jH (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' ≫ PolynomialCocycleExtension.wittMap k a b
  letI : IsMonHom w := hw
  exact ⟨(ComponentAffine.globalIso Y).hom ≫ w, inferInstance, by simpa only [Category.assoc] using hi⟩
omit H [GrpObj H] [IsFinite H.hom] in
/-- The primitive image supplies both target cases. The finite branch
keeps its entire nonreduced algebra. The Ga branch uses both group directions. -/
theorem primitive (R : Type u) [CommRing R] [Algebra k R]
    [GrpObj (AffineEtaleReduction.affine (A := k) R)] (r : R)
    (hr : AffineEtaleReduction.comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1) :
    let B := PrimitiveImageAlgebra.algebra (k := k) R r
    letI := PrimitiveImageAlgebra.group (k := k) R r hr
    ∀ (p : Y ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom p]
      (i : AdditiveGroupScheme.object k ⟶ Y) [IsMonHom i],
      IsPullback i (toUnit _) p η[AffineEtaleReduction.affine (A := k) B] →
      (NaiveOrthogonal.globalPullback p).toRingHom.FaithfullyFlat →
      ∃ w : Y ⟶ WittTwo.object k, IsMonHom w ∧ i ≫ w = WittTwo.inclusion k := by
  let B := PrimitiveImageAlgebra.algebra (k := k) R r
  letI := PrimitiveImageAlgebra.group (k := k) R r hr
  dsimp only
  intro p hp i hi hk hff
  let H := AffineEtaleReduction.affine (A := k) B
  letI : IsAffine H.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  rcases PrimitiveImageAlgebra.finite_or_ga R r hr with hfin | ⟨e,he,hh,hinv⟩
  · letI : IsFinite H.hom := hfin
    letI : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing H)) :=
      AffineFieldFlat.coordinateGroup H
    letI : IsMonHom (ComponentAffine.globalIso H).hom := CategoryTheory.isMonHom_ofIso _
    let jH := PrimitiveImageAlgebra.inclusion (k := k) R r
    letI : IsMonHom jH := PrimitiveImageAlgebra.inclusion_isMonHom R r hr
    letI : IsClosedImmersion jH.left := PrimitiveImageAlgebra.inclusion_closed R r hr
    exact finite H jH (p ≫ (ComponentAffine.globalIso H).hom) i
      (AffineExtensionTarget.kernel p (ComponentAffine.globalIso H) i hk)
      (AffineExtensionCoordinates.quotient_faithfullyFlat p hff)
  · letI : IsMonHom e.hom := hh
    letI : IsAffine (AdditiveGroupScheme.object k).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (AdditiveGroupScheme.Ring k))))
    exact ga (p ≫ e.hom) i (AffineExtensionTarget.kernel p e i hk)
      (AffineExtensionTarget.faithfullyFlat p e hff)
end LocalDensityMass.AffineExtensionWitt
