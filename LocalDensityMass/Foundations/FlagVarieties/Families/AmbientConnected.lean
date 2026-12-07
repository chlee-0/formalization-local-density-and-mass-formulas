import LocalDensityMass.Foundations.FlagVarieties.Families.FlagConnected
import LocalDensityMass.Foundations.FlatDescent.ReducedIdentityPullback

/-! Same ambient reduced identity component. Every old candidate and
the same chosen Borel factor into it; entire flag pullbacks retain their
reduced identity components and whole dimensions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] flagConnectedSourceCentralQGroup flagConnectedSourceCentralQAffine
  flagConnectedSourceCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] flagConnectedSourceFieldQGroup flagConnectedSourceFieldQAffine
  flagConnectedSourceFieldQFT

/-- Same reduced identity component of the true ambient E. -/
abbrev quotientFieldAmbientConnectedObject := SolvableConnectedComponent.object ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
def quotientFieldAmbientConnectedGroup :
    GrpObj (L.quotientFieldAmbientConnectedObject D m hm K) :=
  SolvableConnectedComponent.groupObject ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
local instance ambientConnectedGroup : GrpObj (L.quotientFieldAmbientConnectedObject D m hm K) :=
  L.quotientFieldAmbientConnectedGroup D m hm K
def quotientFieldAmbientConnectedInclusion :
    L.quotientFieldAmbientConnectedObject D m hm K ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) :=
  SolvableConnectedComponent.inclusion ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))

theorem quotientFieldAmbientConnectedInclusion_group :
    IsMonHom (L.quotientFieldAmbientConnectedInclusion D m hm K) :=
  SolvableConnectedComponent.inclusion_isMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
theorem quotientFieldAmbientConnectedInclusion_closed :
    IsClosedImmersion (L.quotientFieldAmbientConnectedInclusion D m hm K).left :=
  SolvableConnectedComponent.inclusion_closed ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
theorem quotientFieldAmbientConnected_geometry :
    IsAffine (L.quotientFieldAmbientConnectedObject D m hm K).left ∧
    LocallyOfFiniteType (L.quotientFieldAmbientConnectedObject D m hm K).hom ∧
    IsReduced (L.quotientFieldAmbientConnectedObject D m hm K).left ∧
    Smooth (L.quotientFieldAmbientConnectedObject D m hm K).hom ∧
    ConnectedSpace (L.quotientFieldAmbientConnectedObject D m hm K).left := by
  have h := SolvableConnectedComponent.geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, SolvableConnectedComponent.connected ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))⟩
theorem quotientFieldAmbientConnected_dimension :
    topologicalKrullDim (L.quotientFieldAmbientConnectedObject D m hm K).left =
      topologicalKrullDim (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left := SolvableConnectedComponent.dimension ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))

/-- Every existing candidate retains its same object and series inside H. -/
def quotientFieldCandidateInAmbientConnected
    (candidate : BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K) :=
  BorelSubgroup.inIdentity ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) candidate
theorem quotientFieldCandidateInAmbientConnected_object
    (candidate : BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    (L.quotientFieldCandidateInAmbientConnected D m hm K candidate).object = candidate.object := rfl
theorem quotientFieldCandidateInAmbientConnected_triangle
    (candidate : BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    (L.quotientFieldCandidateInAmbientConnected D m hm K candidate).inclusion ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K = candidate.inclusion :=
  BorelSubgroup.inIdentity_triangle ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) candidate
theorem quotientFieldCandidateInAmbientConnected_unique
    (candidate : BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (q : candidate.object ⟶ L.quotientFieldAmbientConnectedObject D m hm K)
    (hq : q ≫ L.quotientFieldAmbientConnectedInclusion D m hm K = candidate.inclusion) :
    q = (L.quotientFieldCandidateInAmbientConnected D m hm K candidate).inclusion :=
  BorelSubgroup.candidateToIdentity_unique ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) candidate q hq

/-- The same old chosen Borel, not a new maximal or maximum-dimensional choice. -/
def quotientFieldBorelInAmbientConnected :
    BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K) :=
  L.quotientFieldCandidateInAmbientConnected D m hm K (L.quotientFieldBorel D m hm K)

theorem quotientFieldBorelInAmbientConnected_object :
    (L.quotientFieldBorelInAmbientConnected D m hm K).object =
      (L.quotientFieldBorel D m hm K).object := rfl
theorem quotientFieldBorelInAmbientConnected_triangle :
    (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K =
      (L.quotientFieldBorel D m hm K).inclusion :=
  BorelSubgroup.inIdentity_triangle ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) _
theorem quotientFieldBorelInAmbientConnected_maximal :
    BorelSubgroup.IsMaximal (L.quotientFieldAmbientConnectedObject D m hm K)
      (L.quotientFieldBorelInAmbientConnected D m hm K) :=
  BorelSubgroup.inIdentity_maximal ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) _ (L.quotientFieldBorel_maximal D m hm K)

/-- Maximum dimension remains the same open property in the connected smooth ambient. -/
theorem quotientFieldBorelInAmbientConnected_maximum_iff :
    (∀ candidate : BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K),
      topologicalKrullDim candidate.object.left ≤
        topologicalKrullDim (L.quotientFieldBorelInAmbientConnected D m hm K).object.left) ↔
    (∀ candidate : BorelSubgroup.Candidate ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)),
      topologicalKrullDim candidate.object.left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) :=
  BorelSubgroup.inIdentity_maximum_iff _ _

attribute [local instance] flagConnectedSourceGLGroup flagConnectedSourceClosedGroup
  flagConnectedSourceInclusionGroup flagConnectedAffine flagConnectedFinite flagConnectedClosed
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- Entire flag stabilizer pulled back to H, not its reduced substitute. -/
abbrev quotientFieldFlagAmbientConnectedObject := ReducedIdentityPullback.object ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)
def quotientFieldFlagAmbientConnectedGroup :
    GrpObj (L.quotientFieldFlagAmbientConnectedObject D m hm K s) :=
  ReducedIdentityPullback.groupObject ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)
local instance flagAmbientConnectedGroup :
    GrpObj (L.quotientFieldFlagAmbientConnectedObject D m hm K s) :=
  L.quotientFieldFlagAmbientConnectedGroup D m hm K s
local instance flagAmbientConnectedAffine : IsAffine (L.quotientFieldFlagAmbientConnectedObject D m hm K s).left :=
  (ReducedIdentityPullback.geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)).1
local instance flagAmbientConnectedFinite : LocallyOfFiniteType (L.quotientFieldFlagAmbientConnectedObject D m hm K s).hom :=
  (ReducedIdentityPullback.geometry ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)).2
local instance oldFlagComponentGroup : GrpObj (L.quotientFieldFlagConnectedObject D m hm K s) :=
  L.quotientFieldFlagConnectedGroup D m hm K s
local instance pullbackFlagComponentGroup :
    GrpObj (SolvableConnectedComponent.object (L.quotientFieldFlagAmbientConnectedObject D m hm K s)) :=
  SolvableConnectedComponent.groupObject (L.quotientFieldFlagAmbientConnectedObject D m hm K s)

/-- Both whole closed group projections and their exact ambient triangle. -/
theorem quotientFieldFlagAmbientConnected_projections :
    IsMonHom (ReducedIdentityPullback.first ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)) ∧
    IsMonHom (ReducedIdentityPullback.second ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)) ∧
    IsClosedImmersion (ReducedIdentityPullback.first ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)).left ∧
    IsClosedImmersion (ReducedIdentityPullback.second ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)).left ∧
    ReducedIdentityPullback.first ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s) ≫ L.quotientFieldAmbientConnectedInclusion D m hm K =
      ReducedIdentityPullback.second ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s) ≫ (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  ⟨ReducedIdentityPullback.first_group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s), ReducedIdentityPullback.second_group ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s),
    ReducedIdentityPullback.first_closed ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s), ReducedIdentityPullback.second_closed ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s),
    ReducedIdentityPullback.triangle ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)⟩

theorem quotientFieldFlagAmbientConnected_dimension :
    topologicalKrullDim (L.quotientFieldFlagAmbientConnectedObject D m hm K s).left =
      topologicalKrullDim ((L.quotientFieldFlagClosedObject D m hm K s)).left := ReducedIdentityPullback.dimension ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)

/-- Component Iso with both inverse maps to the same old flag component. -/
def quotientFieldFlagAmbientConnectedComponentIso :
    L.quotientFieldFlagConnectedObject D m hm K s ≅
      SolvableConnectedComponent.object (L.quotientFieldFlagAmbientConnectedObject D m hm K s) :=
  ReducedIdentityPullback.componentIso ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s)

theorem quotientFieldFlagAmbientConnectedComponentIso_group :
    IsMonHom (L.quotientFieldFlagAmbientConnectedComponentIso D m hm K s).hom ∧
    IsMonHom (L.quotientFieldFlagAmbientConnectedComponentIso D m hm K s).inv :=
  ReducedIdentityPullback.componentIso_group _ _

theorem quotientFieldFlagAmbientConnectedComponentIso_projections :
    (L.quotientFieldFlagAmbientConnectedComponentIso D m hm K s).hom ≫
      SolvableConnectedComponent.inclusion (L.quotientFieldFlagAmbientConnectedObject D m hm K s) ≫
        ReducedIdentityPullback.second ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
          (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s) =
      L.quotientFieldFlagConnectedToFlag D m hm K s ∧
    (L.quotientFieldFlagAmbientConnectedComponentIso D m hm K s).inv ≫
      L.quotientFieldFlagConnectedToFlag D m hm K s =
      SolvableConnectedComponent.inclusion (L.quotientFieldFlagAmbientConnectedObject D m hm K s) ≫
        ReducedIdentityPullback.second ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
          (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  ReducedIdentityPullback.componentIso_projections _ _

theorem quotientFieldCompleteFlagAmbientConnected_series
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagAmbientConnectedObject D m hm K s) :=
  ReducedIdentityPullback.series ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldFlagClosedInclusion D m hm K s) (L.quotientFieldCompleteFlagClosedObject_series D m hm K s hs hh hl)

/-- The existing complete-flag candidate in H keeps the same component object. -/
def quotientFieldCompleteFlagCandidateInAmbientConnected
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.Candidate (L.quotientFieldAmbientConnectedObject D m hm K) :=
  BorelSubgroup.inIdentity ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldCompleteFlagCandidate D m hm K s hs hh hl)

theorem quotientFieldCompleteFlagCandidateInAmbientConnected_object
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (L.quotientFieldCompleteFlagCandidateInAmbientConnected D m hm K s hs hh hl).object =
      L.quotientFieldFlagConnectedObject D m hm K s := rfl

theorem quotientFieldCompleteFlagCandidateInAmbientConnected_triangle
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (L.quotientFieldCompleteFlagCandidateInAmbientConnected D m hm K s hs hh hl).inclusion ≫
      L.quotientFieldAmbientConnectedInclusion D m hm K =
      L.quotientFieldFlagConnectedToFlag D m hm K s ≫ (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  (BorelSubgroup.inIdentity_triangle ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldCompleteFlagCandidate D m hm K s hs hh hl)).trans
    (L.quotientFieldCompleteFlagCandidate_triangle D m hm K s hs hh hl)

theorem quotientFieldCompleteFlagCandidateInAmbientConnected_dimension
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    topologicalKrullDim (L.quotientFieldCompleteFlagCandidateInAmbientConnected D m hm K s hs hh hl).object.left =
      topologicalKrullDim ((L.quotientFieldFlagClosedObject D m hm K s)).left :=
  L.quotientFieldCompleteFlagCandidate_dimension D m hm K s hs hh hl

end LocalDensityMass.BasedLattice
