import LocalDensityMass.Foundations.Unipotence.IdentityCentralQuotientWitt
import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionWitt
import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionComparison
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.Representations.IdentityCentralPrimitiveCharacters

/-! The Witt extension obstruction for all E maps.
No Witt extension/pushout/classification or primitive-generation certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance retractGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance retractAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance retractReduced : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance retractGammaReduced : _root_.IsReduced
    (NaiveOrthogonal.globalRing (L.identityCentralElementaryObject D m hm)) := inferInstance
local instance retractTarget : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ
local instance retractGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ


section GaQuotient
variable (S : Type u) [CommRing S] [Algebra κ S]
  [Algebra (AdditiveGroupScheme.Ring κ) S] [IsScalarTower κ (AdditiveGroupScheme.Ring κ) S]
  [GrpObj (AffineEtaleReduction.affine (A := κ) S)] [IsCommMonObj (AffineEtaleReduction.affine (A := κ) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) S)]
  (i : AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom i]
  (hk : IsPullback i (CartesianMonoidalCategory.toUnit _)
    (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) S)
    η[AdditiveGroupScheme.object κ])
  [Module.FaithfullyFlat (AdditiveGroupScheme.Ring κ) S]
  (q : L.identityCentralGaProduct D m hm ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

include hk hff in
/-- Ga-extension Witt map and E quotient obstruction construct retraction. -/
theorem identityCentralGaExtension_retract :
    ∃ g : AffineEtaleReduction.affine (A := κ) S ⟶ AdditiveGroupScheme.object κ,
      IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨a,b,_,_,hf,hi,_⟩ := GaQuotientExtensionWitt.exists_witt_pullback S i hk
  let f := GaQuotientExtensionComparison.comparison S i hk ≫ PolynomialCocycleExtension.wittMap κ a b
  letI : IsMonHom f := hf
  exact L.identityCentralGaQuotientWitt_retract D m hm q hff i f hi

include hk hff in
/-- Conditional source character extension from commuting relation.
No section,cocycle,Witt map,retraction or IsPushout certificate is supplied. -/
theorem identityCentralGaExtension_extend
    {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
    (n : N ⟶ L.identityCentralElementaryObject D m hm)
    (φ : N ⟶ AdditiveGroupScheme.object κ)
    (hcomm : n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ i) :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  obtain ⟨g,hg,hr⟩ := L.identityCentralGaExtension_retract D m hm S i hk q hff
  letI := hg
  exact ProductQuotientWittFactor.extend_of_retract q n φ i g hr hcomm
end GaQuotient

section FiniteQuotient
variable (H : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj H] [IsFinite H.hom]
local instance finiteRetractAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance finiteRetractGammaGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H
variable (j : H ⟶ AdditiveGroupScheme.object κ) [IsClosedImmersion j.left] [IsMonHom j]
  (S : Type u) [CommRing S] [Algebra κ S]
  [Algebra (NaiveOrthogonal.globalRing H) S] [IsScalarTower κ (NaiveOrthogonal.globalRing H) S]
  [GrpObj (AffineEtaleReduction.affine (A := κ) S)] [IsCommMonObj (AffineEtaleReduction.affine (A := κ) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) S)]
  (i : AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom i]
  (hk : IsPullback i (CartesianMonoidalCategory.toUnit _)
    (AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) S)
    η[AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)])
  [Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) S]
  (q : L.identityCentralGaProduct D m hm ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

include j hk hff in
/-- Same finite H may be nonreduced. Finite-H Witt data yield retraction. -/
theorem identityCentralFiniteExtension_retract :
    ∃ g : AffineEtaleReduction.affine (A := κ) S ⟶ AdditiveGroupScheme.object κ,
      IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨a,b,_,_,hf,hi,_⟩ := FiniteGaExtensionComparison.exists_witt_pullback H j S i hk
  let f := FiniteGaExtensionComparison.comparison H j S i hk ≫ PolynomialCocycleExtension.wittMap κ a b
  letI : IsMonHom f := hf
  exact L.identityCentralGaQuotientWitt_retract D m hm q hff i f hi

include j hk hff in
theorem identityCentralFiniteExtension_extend
    {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
    (n : N ⟶ L.identityCentralElementaryObject D m hm)
    (φ : N ⟶ AdditiveGroupScheme.object κ)
    (hcomm : n ≫ ProductQuotientWittFactor.left ≫ q = φ ≫ i) :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  obtain ⟨g,hg,hr⟩ := L.identityCentralFiniteExtension_retract D m hm H j S i hk q hff
  letI := hg
  exact ProductQuotientWittFactor.extend_of_retract q n φ i g hr hcomm
end FiniteQuotient
end LocalDensityMass.BasedLattice
