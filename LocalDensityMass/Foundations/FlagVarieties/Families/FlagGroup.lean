import LocalDensityMass.Foundations.FlagVarieties.Families.CompleteFlag
import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagGroup
import LocalDensityMass.Foundations.Unipotence.ClosedSubgroupSolvableSeries
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagStabilizer

/-! Same entire closed coefficient flag stabilizers are group
schemes for ANY finite list. Both old chosen Borel isomorphism fields are group
maps; its existing finite scheme series restricts to same chosen flag. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance flagGroupSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagGroupSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagGroupSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance flagGroupSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagGroupSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagGroupSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance flagGroupSourceGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

/-- Same old whole closed coefficient scheme for ANY subspace list. -/
abbrev quotientFieldFlagClosedObject
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :=
  SchemeLinear.flagClosedObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

local instance flagGroupSourceClosedGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

/-- Inclusion into same E, without replacing any flag equations. -/
def quotientFieldFlagClosedInclusion
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    L.quotientFieldFlagClosedObject D m hm K s ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm) :=
  SchemeLinear.flagClosedInclusion _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

theorem quotientFieldFlagClosedInclusion_group
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsMonHom (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  SchemeLinear.flagClosedInclusion_isMonHom _ _ _ s

theorem quotientFieldFlagClosedInclusion_closed
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsClosedImmersion (L.quotientFieldFlagClosedInclusion D m hm K s).left :=
  SchemeLinear.flagClosedInclusion_closed _ _ _ s

/-- Same arbitrary whole flag stabilizer is affine and locally finite type;
its closedness does not assert smoothness or reducedness. -/
theorem quotientFieldFlagClosed_geometry
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsAffine (L.quotientFieldFlagClosedObject D m hm K s).left ∧
    LocallyOfFiniteType (L.quotientFieldFlagClosedObject D m hm K s).hom := by
  let j := L.quotientFieldFlagClosedInclusion D m hm K s
  letI : IsClosedImmersion j.left := L.quotientFieldFlagClosedInclusion_closed D m hm K s
  haveI : IsAffine (L.quotientFieldFlagClosedObject D m hm K s).left :=
    isAffine_of_isAffineHom j.left
  have ht : LocallyOfFiniteType (j.left ≫ ((Over.pullback
      (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)).hom) := inferInstance
  exact ⟨inferInstance,j.w ▸ ht⟩

/-- Every scheme receives the exact stabilizer subgroup, with both
whole scalar operators on every affine probe. No receiver geometry premise. -/
def quotientFieldFlagClosedPoints
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (X ⟶ L.quotientFieldFlagClosedObject D m hm K s) ≃*
      SchemeLinear.flagPointSubgroup _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) s X :=
  SchemeLinear.flagPointsMulEquiv _ _ _ s X

theorem quotientFieldFlagClosed_points_inclusion
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    (L.quotientFieldFlagClosedPoints D m hm K s X p).val =
      p ≫ L.quotientFieldFlagClosedInclusion D m hm K s := rfl

/-- The OLD regular same Borel→chosen flag factor respects both group diagrams. -/
theorem quotientFieldBorelFlagToClosed_group :
    IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K) :=
  SchemeLinear.flagFactor_isMonHom _ _ _ _
    (L.quotientFieldBorel D m hm K).inclusion
    (L.quotientFieldBorelFlagToClosed D m hm K)
    (L.quotientFieldBorelFlagToClosed_triangle D m hm K)

/-- The OLD regular inverse respects both group diagrams by E cancellation. -/
theorem quotientFieldBorelFlagFromClosed_group :
    IsMonHom (L.quotientFieldBorelFlagFromClosed D m hm K) := by
  letI : IsMonHom (L.quotientFieldBorelFlagClosedInclusion D m hm K) :=
    SchemeLinear.flagClosedInclusion_isMonHom _ _ _
      (L.quotientFieldBorelChevalleyFlag D m hm K)
  letI : Mono (L.quotientFieldBorel D m hm K).inclusion :=
    Over.mono_of_mono_left _
  exact GroupSchemeKernel.factor_isMonHom (L.quotientFieldBorel D m hm K).inclusion
    (L.quotientFieldBorelFlagClosedInclusion D m hm K)
    (L.quotientFieldBorelFlagFromClosed D m hm K)
    (L.quotientFieldBorelFlagFromClosed_triangle D m hm K)

/-- Same chosen flag stabilizer has a finite scheme series.
This does not assert a scheme series for an arbitrary other complete flag. -/
theorem quotientFieldBorelFlagClosed_series :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldBorelFlagClosedObject D m hm K) := by
  letI := L.quotientFieldBorelFlagFromClosed_group D m hm K
  haveI : IsIso (L.quotientFieldBorelFlagFromClosed D m hm K) :=
    inferInstanceAs (IsIso (L.quotientFieldBorelFlagStabilizerIso D m hm K).inv)
  exact (L.quotientFieldBorel D m hm K).series.of_mono
    (L.quotientFieldBorelFlagFromClosed D m hm K)

/-- Points preserve entire Gamma(X)-scalar images in both
operators. No affine/reduced/nonempty premise on X. -/
theorem quotientFieldFlagClosed_preserves
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s)
    (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (hW : W ∈ s) (d : Bool)
    (z : NaiveOrthogonal.globalRing X ⊗[K] (L.quotientFieldBorelLineIndex D m hm K → K))
    (hz : z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
      (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)) :
    L.quotientFieldFlagOperator D m hm K X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s) d z ∈
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) :=
  SchemeLinear.flagClosed_point_preserves (L.quotientFieldBorelLineBasis D m hm K)
    _ (L.quotientFieldBorelLineRepresentation D m hm K) s X p W hW d z hz

/-- ANY complete flag's entire closed stabilizer has solvable
points on every Scheme. This still does not infer a scheme series. -/
theorem quotientFieldCompleteFlagClosed_points_solvable
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤)
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    Group.IsSolvable (X ⟶ L.quotientFieldFlagClosedObject D m hm K s) := by
  letI := L.quotientFieldFlagClosedInclusion_group D m hm K s
  letI : Mono (L.quotientFieldFlagClosedInclusion D m hm K s) :=
    SchemeLinear.flagClosedInclusion_mono _ _ _ s
  let f := GroupSchemeKernel.pointHom (L.quotientFieldFlagClosedInclusion D m hm K s) X
  letI : Group.IsSolvable f.range :=
    L.quotientFieldCompleteFlag_subgroup_solvable D m hm K s hs hh hl X f.range
      (by
        rintro e ⟨p,rfl⟩ W hW d z hz
        exact L.quotientFieldFlagClosed_preserves D m hm K s X p W hW d z hz)
  exact Group.isSolvable_of_isSolvable_injective (f := f.rangeRestrict) (by
    intro p q h
    exact (cancel_mono (L.quotientFieldFlagClosedInclusion D m hm K s)).mp
      (congrArg Subtype.val h))

end LocalDensityMass.BasedLattice
