import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineExtensionCoordinates
import LocalDensityMass.Foundations.Unipotence.GaGraphQuotientScheme
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralExtensionRetract

/-! The bottom extension is transported through its Γ-Spec iso
into the Witt providers. No supplied Witt/retraction certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {d : ℕ}
  (L : BasedLattice A F d) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance modelGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance modelIsAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance nativeGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ
local instance productAffine : IsAffine (L.identityCentralGaProduct D m hm).left :=
  GaGraphQuotientScheme.product_affine

section Ga
variable {Y : Over (NaiveOrthogonal.Base (A := κ))} [IsAffine Y.left] [GrpObj Y] [IsCommMonObj Y]
  (f : Y ⟶ AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)) [IsMonHom f]
  (i : AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)])
  (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat)
  (q : L.identityCentralGaProduct D m hm ⟶ Y) [IsMonHom q]
  (hqq : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
include hk hff hqq in
/-- Same extension and quotient construct the character. No coordinate,
relative algebra,Module.FF,Witt map or retraction certificate is supplied. -/
theorem scheme_identityCentralGaExtension_extend
    {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
    (n : N ⟶ L.identityCentralElementaryObject D m hm)
    (φ : N ⟶ AdditiveGroupScheme.object κ)
    (hcomm : n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ i) :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  letI := AffineExtensionCoordinates.algebra (AdditiveGroupScheme.Ring κ) f
  letI := AffineExtensionCoordinates.tower (AdditiveGroupScheme.Ring κ) f
  letI : Module.FaithfullyFlat (AdditiveGroupScheme.Ring κ) (NaiveOrthogonal.globalRing Y) :=
    AffineExtensionCoordinates.faithfullyFlat (AdditiveGroupScheme.Ring κ) f hff
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing Y)) :=
    AffineExtensionCoordinates.group Y
  letI := AffineExtensionCoordinates.hom_isMonHom Y
  letI := AffineExtensionCoordinates.commutative Y
  letI := AffineExtensionCoordinates.projection_isMonHom (AdditiveGroupScheme.Ring κ) f
  have hk' := AffineExtensionCoordinates.kernel_isPullback (AdditiveGroupScheme.Ring κ) f i hk
  have hq' := AffineExtensionCoordinates.quotient_faithfullyFlat q hqq
  have hc' : n ≫ ProductQuotientWittFactor.left ≫ q ≫ (ComponentAffine.globalIso Y).hom =
      φ ≫ (i ≫ (ComponentAffine.globalIso Y).hom) := by
    simpa only [Category.assoc] using congrArg (fun v => v ≫ (ComponentAffine.globalIso Y).hom) hcomm
  exact L.identityCentralGaExtension_extend D m hm (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' (q ≫ (ComponentAffine.globalIso Y).hom) hq' n φ hc'
end Ga

section Finite
variable (H : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj H] [IsFinite H.hom]
local instance nativeFiniteAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance nativeFiniteGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H
variable (j : H ⟶ AdditiveGroupScheme.object κ) [IsClosedImmersion j.left] [IsMonHom j]
variable {Y : Over (NaiveOrthogonal.Base (A := κ))} [IsAffine Y.left] [GrpObj Y] [IsCommMonObj Y]
  (f : Y ⟶ AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) [IsMonHom f]
  (i : AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom i]
  (hk : IsPullback i (toUnit _) f η[AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)])
  (hff : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat)
  (q : L.identityCentralGaProduct D m hm ⟶ Y) [IsMonHom q]
  (hqq : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)
include hk hff hqq j in
/-- Same extension and quotient construct the character. No coordinate,
relative algebra,Module.FF,Witt map or retraction certificate is supplied. -/
theorem scheme_identityCentralFiniteExtension_extend
    {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
    (n : N ⟶ L.identityCentralElementaryObject D m hm)
    (φ : N ⟶ AdditiveGroupScheme.object κ)
    (hcomm : n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ i) :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  letI := AffineExtensionCoordinates.algebra (NaiveOrthogonal.globalRing H) f
  letI := AffineExtensionCoordinates.tower (NaiveOrthogonal.globalRing H) f
  letI : Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) (NaiveOrthogonal.globalRing Y) :=
    AffineExtensionCoordinates.faithfullyFlat (NaiveOrthogonal.globalRing H) f hff
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing Y)) :=
    AffineExtensionCoordinates.group Y
  letI := AffineExtensionCoordinates.hom_isMonHom Y
  letI := AffineExtensionCoordinates.commutative Y
  letI := AffineExtensionCoordinates.projection_isMonHom (NaiveOrthogonal.globalRing H) f
  have hk' := AffineExtensionCoordinates.kernel_isPullback (NaiveOrthogonal.globalRing H) f i hk
  have hq' := AffineExtensionCoordinates.quotient_faithfullyFlat q hqq
  have hc' : n ≫ ProductQuotientWittFactor.left ≫ q ≫ (ComponentAffine.globalIso Y).hom =
      φ ≫ (i ≫ (ComponentAffine.globalIso Y).hom) := by
    simpa only [Category.assoc] using congrArg (fun v => v ≫ (ComponentAffine.globalIso Y).hom) hcomm
  exact L.identityCentralFiniteExtension_extend D m hm H j (NaiveOrthogonal.globalRing Y)
    (i ≫ (ComponentAffine.globalIso Y).hom) hk' (q ≫ (ComponentAffine.globalIso Y).hom) hq' n φ hc'
end Finite
end LocalDensityMass.BasedLattice
