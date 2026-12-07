import LocalDensityMass.Foundations.FlagVarieties.Families.FlagSeries
import LocalDensityMass.Geometry.Components.ComponentSchemes.SolvableConnectedComponent

/-! Same entire flag stabilizer and its reduced identity
component: connected smooth series and whole dimension comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct commutatorElement
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance flagConnectedSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagConnectedSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagConnectedSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance flagConnectedSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagConnectedSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagConnectedSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance flagConnectedSourceGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

local instance flagConnectedSourceClosedGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

local instance flagConnectedSourceInclusionGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsMonHom (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  L.quotientFieldFlagClosedInclusion_group D m hm K s

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
local instance flagConnectedAffine : IsAffine (L.quotientFieldFlagClosedObject D m hm K s).left :=
  (L.quotientFieldFlagClosed_geometry D m hm K s).1
local instance flagConnectedFinite : LocallyOfFiniteType (L.quotientFieldFlagClosedObject D m hm K s).hom :=
  (L.quotientFieldFlagClosed_geometry D m hm K s).2
local instance flagConnectedClosed : IsClosedImmersion (L.quotientFieldFlagClosedInclusion D m hm K s).left :=
  L.quotientFieldFlagClosedInclusion_closed D m hm K s

/-- Reduced identity component of same entire coefficient flag group. -/
abbrev quotientFieldFlagConnectedObject :=
  SolvableConnectedComponent.object (L.quotientFieldFlagClosedObject D m hm K s)
def quotientFieldFlagConnectedToFlag : L.quotientFieldFlagConnectedObject D m hm K s ⟶
    L.quotientFieldFlagClosedObject D m hm K s :=
  SolvableConnectedComponent.inclusion _
def quotientFieldFlagConnectedGroup : GrpObj (L.quotientFieldFlagConnectedObject D m hm K s) :=
  SolvableConnectedComponent.groupObject _
local instance flagConnectedOwnGroup : GrpObj (L.quotientFieldFlagConnectedObject D m hm K s) :=
  L.quotientFieldFlagConnectedGroup D m hm K s

theorem quotientFieldFlagConnectedToFlag_group :
    IsMonHom (L.quotientFieldFlagConnectedToFlag D m hm K s) :=
  SolvableConnectedComponent.inclusion_isMonHom _
theorem quotientFieldFlagConnectedToFlag_closed :
    IsClosedImmersion (L.quotientFieldFlagConnectedToFlag D m hm K s).left :=
  SolvableConnectedComponent.inclusion_closed _

/-- Connected smooth reduced geometry, NEVER asserted of the whole stabilizer. -/
theorem quotientFieldFlagConnected_geometry :
    IsAffine (L.quotientFieldFlagConnectedObject D m hm K s).left ∧
    LocallyOfFiniteType (L.quotientFieldFlagConnectedObject D m hm K s).hom ∧
    IsReduced (L.quotientFieldFlagConnectedObject D m hm K s).left ∧
    Smooth (L.quotientFieldFlagConnectedObject D m hm K s).hom ∧
    ConnectedSpace (L.quotientFieldFlagConnectedObject D m hm K s).left := by
  have h := SolvableConnectedComponent.geometry (L.quotientFieldFlagClosedObject D m hm K s)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,SolvableConnectedComponent.connected _⟩

/-- The reduced identity component retains the entire stabilizer dimension. -/
theorem quotientFieldFlagConnected_dimension :
    topologicalKrullDim (L.quotientFieldFlagConnectedObject D m hm K s).left =
      topologicalKrullDim (L.quotientFieldFlagClosedObject D m hm K s).left :=
  SolvableConnectedComponent.dimension _

/-- ANY COMPLETE flag has a series on its reduced identity component. -/
theorem quotientFieldCompleteFlagConnected_series
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagConnectedObject D m hm K s) :=
  SolvableConnectedComponent.series _ (L.quotientFieldCompleteFlagClosedObject_series D m hm K s hs hh hl)

/-- Connected smooth solvable closed subgroup candidate in same E.
No maximum-dimensionality, properness or conjugacy conclusion is supplied. -/
def quotientFieldCompleteFlagCandidate
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :=
  SolvableConnectedComponent.candidate _ (L.quotientFieldFlagClosedInclusion D m hm K s)
    (L.quotientFieldCompleteFlagClosedObject_series D m hm K s hs hh hl)

theorem quotientFieldCompleteFlagCandidate_object
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (L.quotientFieldCompleteFlagCandidate D m hm K s hs hh hl).object =
      L.quotientFieldFlagConnectedObject D m hm K s := rfl

theorem quotientFieldCompleteFlagCandidate_triangle
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (L.quotientFieldCompleteFlagCandidate D m hm K s hs hh hl).inclusion =
      L.quotientFieldFlagConnectedToFlag D m hm K s ≫
        L.quotientFieldFlagClosedInclusion D m hm K s := rfl

theorem quotientFieldCompleteFlagCandidate_dimension
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    topologicalKrullDim (L.quotientFieldCompleteFlagCandidate D m hm K s hs hh hl).object.left =
      topologicalKrullDim (L.quotientFieldFlagClosedObject D m hm K s).left :=
  SolvableConnectedComponent.candidate_dimension _ _ _

end LocalDensityMass.BasedLattice
