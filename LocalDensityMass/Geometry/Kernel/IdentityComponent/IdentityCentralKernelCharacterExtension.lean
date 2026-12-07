import LocalDensityMass.Foundations.Unipotence.IdentityCentralCocycleGroup
import LocalDensityMass.Foundations.Unipotence.IdentityCentralWittExtension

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
local instance connectedKernelSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance connectedKernelSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance connectedKernelSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance connectedKernelSourceIsoGroup : IsMonHom
    (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom :=
  (L.identityCentralElementaryGamma_group_iso D m hm).1
local instance connectedKernelSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

section Ga
variable
  [Algebra (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm)]
  [IsScalarTower κ (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm))]
  [Module.FaithfullyFlat (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm)]
  {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (n : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom n]
  (hk : IsPullback n (toUnit N)
    ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
      AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm))
    η[AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)])
  (φ : N ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ]
include hk in
/-- Bottom group/extension/quotient/coordinates/Witt obstruction construct
a character on same E extending the given whole kernel character.
Only TOP projection/kernel/FF/character data remain inputs. -/
theorem identityCentralGaTopKernelCharacter_extend :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  obtain ⟨hH,t,ht,hn,c,hd,hc,hY,hq,hπ,hi,hker,hff,hqq,hgraph,hright⟩ :=
    L.identityCentralKernelCharacter_groupExtension D m hm (AdditiveGroupScheme.Ring κ) n hk φ
  letI : IsCommMonObj (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)) := hH
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ) ⊗ AdditiveGroupScheme.object κ) :=
    SchemeCocycleGroup.groupObject c hc
  letI : MonObj (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ) ⊗ AdditiveGroupScheme.object κ) :=
    (SchemeCocycleGroup.groupObject c hc).toMonObj
  letI := hY
  letI := hq
  letI := hπ
  letI := hi
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AdditiveGroupScheme.Ring κ))))
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ) ⊗ AdditiveGroupScheme.object κ).left :=
    GaGraphQuotientScheme.product_affine
  have hann : GaGraphPushout.graph n φ ≫ GaGraphQuotientScheme.map
      ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
        AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) (L.identityCentralElementaryGamma D m hm)) t = 1 := by
    simpa only [Hom.one_def] using hgraph.w
  have hcomm := (GaGraphPushout.annihilate_iff n φ _).mp hann
  rw [hright] at hcomm
  exact L.scheme_identityCentralGaExtension_extend D m hm 
    (fst (AffineEtaleReduction.affine (A := κ) (AdditiveGroupScheme.Ring κ)) (AdditiveGroupScheme.object κ))
    SchemeCocycleGroup.inclusion hker hff _ hqq n φ hcomm
end Ga

section Finite
variable (H : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj H] [IsFinite H.hom]
local instance connectedKernelFiniteAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance connectedKernelFiniteGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) :=
  AffineFieldFlat.coordinateGroup H
variable (j : H ⟶ AdditiveGroupScheme.object κ) [IsClosedImmersion j.left] [IsMonHom j]
variable
  [Algebra (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm)]
  [IsScalarTower κ (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm))]
  [Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm)]
  {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N]
  (n : N ⟶ L.identityCentralElementaryObject D m hm) [IsMonHom n]
  (hk : IsPullback n (toUnit N)
    ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
      AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm))
    η[AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)])
  (φ : N ⟶ AdditiveGroupScheme.object κ) [IsMonHom φ]
include hk j in
/-- Bottom group/extension/quotient/coordinates/Witt obstruction construct
a character on same E extending the given whole kernel character.
Only TOP projection/kernel/FF/character data remain inputs. -/
theorem identityCentralFiniteTopKernelCharacter_extend :
    ∃ χ : L.identityCentralElementaryObject D m hm ⟶ AdditiveGroupScheme.object κ,
      IsMonHom χ ∧ n ≫ χ = φ := by
  obtain ⟨hH,t,ht,hn,c,hd,hc,hY,hq,hπ,hi,hker,hff,hqq,hgraph,hright⟩ :=
    L.identityCentralKernelCharacter_groupExtension D m hm (NaiveOrthogonal.globalRing H) n hk φ
  letI : IsCommMonObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) := hH
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H) ⊗ AdditiveGroupScheme.object κ) :=
    SchemeCocycleGroup.groupObject c hc
  letI : MonObj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H) ⊗ AdditiveGroupScheme.object κ) :=
    (SchemeCocycleGroup.groupObject c hc).toMonObj
  letI := hY
  letI := hq
  letI := hπ
  letI := hi
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (NaiveOrthogonal.globalRing H))))
  letI : IsAffine (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H) ⊗ AdditiveGroupScheme.object κ).left :=
    GaGraphQuotientScheme.product_affine
  have hann : GaGraphPushout.graph n φ ≫ GaGraphQuotientScheme.map
      ((ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ≫
        AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) (L.identityCentralElementaryGamma D m hm)) t = 1 := by
    simpa only [Hom.one_def] using hgraph.w
  have hcomm := (GaGraphPushout.annihilate_iff n φ _).mp hann
  rw [hright] at hcomm
  exact L.scheme_identityCentralFiniteExtension_extend D m hm H j
    (fst (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)) (AdditiveGroupScheme.object κ))
    SchemeCocycleGroup.inclusion hker hff _ hqq n φ hcomm
end Finite
end LocalDensityMass.BasedLattice
