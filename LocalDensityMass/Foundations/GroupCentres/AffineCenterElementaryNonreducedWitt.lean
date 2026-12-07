import LocalDensityMass.Foundations.Unipotence.WittTwoDiagonalObstruction
import LocalDensityMass.Foundations.Unipotence.NonreducedProductQuotientWitt
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryVerschiebungHereditary
import LocalDensityMass.Foundations.Unipotence.GaQuotientExtensionWitt
import LocalDensityMass.Foundations.Unipotence.FiniteGaExtensionComparison

/-! Whole Witt obstruction on closed subgroups of the constructed E.
N may be nonreduced. Zero V,coordinates,group structure of the canonical
primitive kernel, and the unique Ga factor are constructed internally. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance nonreducedWittSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance nonreducedWittSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance nonreducedWittSourceCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance nonreducedWittSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance nonreducedWittOwnTarget : GrpObj (WittTwo.object κ) := WittTwo.groupObject κ
local instance nonreducedWittOwnGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

variable {N : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj N] [IsAffine N.left]
  (j : N ⟶ centralElementaryObject G)
  [IsMonHom j] [IsClosedImmersion j.left]
local instance nonreducedWittCoordinates : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing N)) := AffineFieldFlat.coordinateGroup N
include j

/-- Both Gamma-Spec group comparisons and hereditary V construct
the unique group factor. No Reduced/Smooth/connected N hypothesis. -/
theorem centralClosedSubgroup_Witt_factor
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    ∃! g : N ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  let e := ComponentAffine.globalIso N
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso _
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom _
  let fΓ := e.inv ≫ f
  letI : IsMonHom fΓ := CategoryTheory.instIsMonHomComp _ _
  have hV := centralClosedSubgroup_V_value G j
  obtain ⟨gΓ,hgΓ,_⟩ := WittTwo.factor_of_diagonal κ hV fΓ
  letI : IsMonHom gΓ := hgΓ.1
  let g := e.hom ≫ gΓ
  letI : IsMonHom g := CategoryTheory.instIsMonHomComp _ _
  have ht : g ≫ WittTwo.inclusion κ = f := by
    dsimp only [g]
    rw [Category.assoc,hgΓ.2]
    simp only [fΓ,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  refine ⟨g,⟨inferInstance,ht⟩,?_⟩
  intro h hh
  letI : IsClosedImmersion (WittTwo.inclusion κ).left := WittTwo.inclusion_closed κ
  letI : Mono (WittTwo.inclusion κ) := Over.mono_of_mono_left _
  exact (cancel_mono (WittTwo.inclusion κ)).mp (hh.2.trans ht.symm)

theorem centralClosedSubgroup_Witt_first_zero
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ N f).first = 0 := by
  obtain ⟨g,hg,_⟩ := centralClosedSubgroup_Witt_factor G j f
  have he := congrArg (fun p => (WittTwo.schemePointsMulEquiv κ N p).first) hg.2
  rw [WittTwo.inclusion_points] at he
  exact he.symm

omit [IsAffine N.left] in
/-- Affineness from closedness. No affine/reducedness/V/factor
certificate at the whole subgroup terminal. -/
theorem centralClosedSubgroup_Witt_whole
    (f : N ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ N f).first = 0 ∧
      ∃! g : N ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f := by
  letI : IsAffine N.left := isAffine_of_isAffineHom j.left
  exact ⟨centralClosedSubgroup_Witt_first_zero G j f,
    centralClosedSubgroup_Witt_factor G j f⟩

omit [IsAffine N.left] in
theorem centralClosedSubgroupGaProduct_Witt_first_zero
    (f : N ⊗ AdditiveGroupScheme.object κ ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ (N ⊗ AdditiveGroupScheme.object κ) f).first = 0 :=
  NonreducedProductQuotientWitt.product_first_zero
    (fun p _ => (centralClosedSubgroup_Witt_whole G j p).1) f

variable {Y : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj Y]
  (q : N ⊗ AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom q]
  (hff : (NaiveOrthogonal.globalPullback q).toRingHom.FaithfullyFlat)

omit [IsAffine N.left] in
include hff in
theorem centralClosedSubgroupGaQuotient_Witt_first_zero
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] :
    (WittTwo.schemePointsMulEquiv κ Y f).first = 0 :=
  NonreducedProductQuotientWitt.quotient_first_zero q hff
    (fun p _ => (centralClosedSubgroup_Witt_whole G j p).1) f

omit [IsAffine N.left] in
include hff in
theorem centralClosedSubgroupGaQuotient_Witt_factor
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] :
    ∃! g : Y ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ g ≫ WittTwo.inclusion κ = f :=
  NonreducedProductQuotientWitt.exists_unique_factor q hff
    (fun p _ => (centralClosedSubgroup_Witt_whole G j p).1) f

omit [IsAffine N.left] in
include hff in
theorem centralClosedSubgroupGaQuotient_Witt_retract
    (i : AdditiveGroupScheme.object κ ⟶ Y) [IsMonHom i]
    (f : Y ⟶ WittTwo.object κ) [IsMonHom f] (hi : i ≫ f = WittTwo.inclusion κ) :
    ∃ g : Y ⟶ AdditiveGroupScheme.object κ, IsMonHom g ∧ i ≫ g = 𝟙 _ :=
  NonreducedProductQuotientWitt.exists_retract q hff
    (fun p _ => (centralClosedSubgroup_Witt_whole G j p).1) i f hi

end LocalDensityMass.AffineCenter
