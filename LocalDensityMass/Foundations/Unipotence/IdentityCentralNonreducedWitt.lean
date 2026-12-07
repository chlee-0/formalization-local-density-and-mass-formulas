import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryNonreducedWitt
import LocalDensityMass.Foundations.Unipotence.WittTwoDiagonalObstruction
import LocalDensityMass.Foundations.Unipotence.NonreducedProductQuotientWitt
import LocalDensityMass.Foundations.Unipotence.IdentityCentralVerschiebungHereditary
import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionWitt
import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionComparison

/-! Whole Witt obstruction on closed subgroups of the E.
N may be nonreduced. Zero V,coordinates,group structure of the canonical
primitive kernel, and the unique Ga factor are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance extensionNonreducedWittAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance extensionNonreducedWittAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance extensionNonreducedWittAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance nonreducedWittSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance nonreducedWittSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1
local instance nonreducedWittSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance nonreducedWittSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance nonreducedWittOwnTarget : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ
local instance nonreducedWittOwnGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N] [IsAffine N.left]
  (j : N ⟶ L.identityCentralElementaryObject D m hm)
  [IsMonHom j] [IsClosedImmersion j.left]
local instance nonreducedWittCoordinates : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
include j

/-- Both Gamma-Spec group comparisons and hereditary V construct
the unique group factor. No Reduced/Smooth/connected N hypothesis. -/
theorem identityCentralClosedSubgroup_witt_factor
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    ∃! g : N ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_Witt_factor κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc f _

theorem identityCentralClosedSubgroup_witt_first_zero
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ N f).first = 0 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_Witt_first_zero κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ _ j hj hc f _

omit [IsAffine N.left] in
/-- Affineness from closedness. No affine/reducedness/V/factor
certificate at the whole subgroup terminal. -/
theorem identityCentralClosedSubgroup_witt_whole
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ N f).first = 0 ∧
      ∃! g : N ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroup_Witt_whole κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc f _

omit [IsAffine N.left] in
theorem identityCentralClosedSubgroupGaProduct_witt_first_zero
    (f : N ⊗ AdditiveGroupScheme.object κ ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ (N ⊗ AdditiveGroupScheme.object κ) f).first = 0 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGaProduct_Witt_first_zero κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc f _

variable {Y : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj Y]
  (q : N ⊗ AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

omit [IsAffine N.left] in
include hff in
theorem identityCentralClosedSubgroupGaQuotient_witt_first_zero
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ Y f).first = 0 := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGaQuotient_Witt_first_zero κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc Y _ q _ hff f _

omit [IsAffine N.left] in
include hff in
theorem identityCentralClosedSubgroupGaQuotient_witt_factor
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] :
    ∃! g : Y ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGaQuotient_Witt_factor κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc Y _ q _ hff f _

omit [IsAffine N.left] in
include hff in
theorem identityCentralClosedSubgroupGaQuotient_witt_retract
    (i : AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom i]
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] (hi : i ≫ f = WittTwo.inclusion κ) :
    ∃ g : Y ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  have hj : IsMonHom j := inferInstance
  have hc : IsClosedImmersion j.left := inferInstance
  exact @AffineCenter.centralClosedSubgroupGaQuotient_Witt_retract κ _ _ _
    (L.reducedKernelIdentityObject D m hm) _ _ _
    N _ j hj hc Y _ q _ hff i _ f _ hi

omit N [GrpObj N] [IsAffine N.left] j [IsMonHom j] [IsClosedImmersion j.left]
  Y [GrpObj Y] q [IsMonHom q] hff in
/-- Canonical primitive whole kernel retains every nilpotent and supplies
its group/closed inclusion. Every Witt map has a unique Ga group factor. -/
theorem identityCentralPrimitiveWholeKernel_witt_factor
    (r : L.identityCentralPrimitives D m hm) :
    let p := L.identityCentralPrimitiveMap D m hm r.1
    letI : IsMonHom p := L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2
    letI : GrpObj (GroupSchemeKernel.object p) := GroupSchemeKernel.groupObject p
    ∀ (f : GroupSchemeKernel.object p ⟶ WittTwo.object κ) [IsMonHom f],
      ∃! g : GroupSchemeKernel.object p ⟶ AdditiveGroupScheme.object κ,
        IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  let p := L.identityCentralPrimitiveMap D m hm r.1
  letI : IsMonHom p := L.identityCentralPrimitiveMap_isMonHom D m hm r.1 r.2
  letI : GrpObj (GroupSchemeKernel.object p) := GroupSchemeKernel.groupObject p
  letI : IsMonHom (GroupSchemeKernel.inclusion p) := GroupSchemeKernel.inclusion_isMonHom p
  letI : IsClosedImmersion (GroupSchemeKernel.inclusion p).left := GroupSchemeKernel.inclusion_closed p
  dsimp only
  intro f hf
  exact (L.identityCentralClosedSubgroup_witt_whole D m hm (GroupSchemeKernel.inclusion p) f).2

section NativeGaExtension
variable (S : Type u) [CommRing S] [Algebra κ S]
  [Algebra (AdditiveGroupScheme.Ring κ) S] [IsScalarTower κ (AdditiveGroupScheme.Ring κ) S]
  [GrpObj (AffineEtaleReduction.affine (A := κ) S)] [IsCommMonObj (AffineEtaleReduction.affine (A := κ) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) S)]
  (i : AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom i]
  (hk : IsPullback i (CartesianMonoidalCategory.toUnit _)
    (AffineGaExtensionDescent.projection (k := κ) (AdditiveGroupScheme.Ring κ) S) η[AdditiveGroupScheme.object κ])
  [Module.FaithfullyFlat (AdditiveGroupScheme.Ring κ) S]
  (qE : N ⊗ AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom qE]
  (hE : (NaiveOrthogonal.globalPullback qE).toRingHom.FaithfullyFlat)

omit [IsAffine N.left] Y [GrpObj Y] q [IsMonHom q] hff in
include hk hE in
/-- The Ga extension producer supplies Witt map and kernel
triangle. The nonreduced source obstruction supplies group retraction. -/
theorem identityCentralClosedSubgroupGaExtension_retract :
    ∃ g : AffineEtaleReduction.affine (A := κ) S ⟶ AdditiveGroupScheme.object κ,
      IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨a,b,_,_,hf,hi,_⟩ := GaQuotientExtensionWitt.exists_witt_pullback S i hk
  let f := GaQuotientExtensionComparison.comparison S i hk ≫ PolynomialCocycleExtension.wittMap κ a b
  letI : IsMonHom f := hf
  exact L.identityCentralClosedSubgroupGaQuotient_witt_retract D m hm j qE hE i f hi

omit [IsAffine N.left] Y [GrpObj Y] q [IsMonHom q] hff in
include hk hE in
theorem identityCentralClosedSubgroupGaExtension_extend
    {M : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj M]
    (nM : M ⟶ N) (φ : M ⟶ AdditiveGroupScheme.object κ)
    (hcomm : nM ≫ ProductQuotientWittFactor.left ≫ qE = φ ≫ i) :
    ∃ χ : N ⟶ AdditiveGroupScheme.object κ, IsMonHom χ ∧ nM ≫ χ = φ := by
  obtain ⟨g,hg,hr⟩ := L.identityCentralClosedSubgroupGaExtension_retract D m hm j S i hk qE hE
  letI : IsMonHom g := hg
  exact NonreducedProductQuotientWitt.extend_of_retract qE nM φ i g hr hcomm
end NativeGaExtension

section NativeFiniteExtension
variable (H : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj H] [IsFinite H.hom]
local instance nonreducedFiniteAffine : IsAffine H.left := ComponentAffine.finiteScheme_isAffine H
local instance nonreducedFiniteCoordinates : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing H)) := AffineFieldFlat.coordinateGroup H
variable (jH : H ⟶ AdditiveGroupScheme.object κ) [IsClosedImmersion jH.left] [IsMonHom jH]
  (S : Type u) [CommRing S] [Algebra κ S]
  [Algebra (NaiveOrthogonal.globalRing H) S] [IsScalarTower κ (NaiveOrthogonal.globalRing H) S]
  [GrpObj (AffineEtaleReduction.affine (A := κ) S)] [IsCommMonObj (AffineEtaleReduction.affine (A := κ) S)]
  [IsMonHom (AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) S)]
  (i : AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom i]
  (hk : IsPullback i (CartesianMonoidalCategory.toUnit _)
    (AffineGaExtensionDescent.projection (k := κ) (NaiveOrthogonal.globalRing H) S)
    η[AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing H)])
  [Module.FaithfullyFlat (NaiveOrthogonal.globalRing H) S]
  (qE : N ⊗ AdditiveGroupScheme.object κ ⟶ AffineEtaleReduction.affine (A := κ) S) [IsMonHom qE]
  (hE : (NaiveOrthogonal.globalPullback qE).toRingHom.FaithfullyFlat)

omit [IsAffine N.left] Y [GrpObj Y] q [IsMonHom q] hff in
include jH hk hE in
/-- The finite-H producer retains nonreduced H and supplies Witt
map/triangle. No Reduced/Smooth/connected N or retraction certificate. -/
theorem identityCentralClosedSubgroupFiniteExtension_retract :
    ∃ g : AffineEtaleReduction.affine (A := κ) S ⟶ AdditiveGroupScheme.object κ,
      IsMonHom g ∧ i ≫ g = 𝟙 _ := by
  obtain ⟨a,b,_,_,hf,hi,_⟩ := FiniteGaExtensionComparison.exists_witt_pullback H jH S i hk
  let f := FiniteGaExtensionComparison.comparison H jH S i hk ≫ PolynomialCocycleExtension.wittMap κ a b
  letI : IsMonHom f := hf
  exact L.identityCentralClosedSubgroupGaQuotient_witt_retract D m hm j qE hE i f hi

omit [IsAffine N.left] Y [GrpObj Y] q [IsMonHom q] hff in
include jH hk hE in
theorem identityCentralClosedSubgroupFiniteExtension_extend
    {M : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj M]
    (nM : M ⟶ N) (φ : M ⟶ AdditiveGroupScheme.object κ)
    (hcomm : nM ≫ ProductQuotientWittFactor.left ≫ qE = φ ≫ i) :
    NonreducedProductQuotientWitt.CharacterExtension nM φ := by
  obtain ⟨g,hg,hr⟩ := L.identityCentralClosedSubgroupFiniteExtension_retract D m hm j H jH S i hk qE hE
  letI : IsMonHom g := hg
  exact NonreducedProductQuotientWitt.extend_of_retract qE nM φ i g hr hcomm
end NativeFiniteExtension

end LocalDensityMass.BasedLattice
