import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonal
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelKernelSeries
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SchemeFlagJointKernel

/-! Whole joint diagonal kernel of the same flag group,
its regular unitriangular map and exact kernel formulation. -/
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
local instance flagJointSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagJointSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagJointSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance flagJointSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagJointSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagJointSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance flagJointSourceGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

local instance flagJointSourceClosedGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

local instance flagJointSourceInclusionGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsMonHom (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  L.quotientFieldFlagClosedInclusion_group D m hm K s

local instance flagJointScalarGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {N : ℕ} (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)

/-- Entire finite joint unit pullback, in the OLD closed-stage record. -/
def quotientFieldFlagJointKernel :
    WholeCharacterIntersection.Stage (L.quotientFieldFlagClosedObject D m hm K s) :=
  TriangularCharacters.jointKernel _ (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc)

local instance flagJointKernelGroup :
    GrpObj (L.quotientFieldFlagJointKernel D m hm K s c hc).object :=
  (L.quotientFieldFlagJointKernel D m hm K s c hc).group
local instance flagJointKernelInclusionGroup :
    IsMonHom (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion :=
  (L.quotientFieldFlagJointKernel D m hm K s c hc).isMonHom

/-- Exact all-Scheme criterion, retaining every diagonal of both-array representation. -/
theorem quotientFieldFlagJointKernel_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    (∃! q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s c hc).object,
      q ≫ (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion = p) ↔
      ∀ i : Fin N, (L.quotientFieldBorelTriangularArrays D m hm K c X
        (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).matrix i i = 1 := by
  have he := TriangularCharacters.jointKernel_lift_iff _
    (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) X p
  have ha := L.quotientFieldFlagDiagonal_arrays D m hm K s c X p
  exact he.trans (congrArg (fun a => ∀ i : Fin N, a.matrix i i = 1) ha).to_iff

/-- Joint inclusion has normal range over every scheme. -/
theorem quotientFieldFlagJointKernel_normal
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (GroupSchemeKernel.pointHom (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion X).range.Normal :=
  TriangularCharacters.jointKernel_normal _ _ c _ (SchemeLinear.flag_arrays_upper _ _ c _ s hc) X

/-- Regular universal commutator into the whole joint diagonal kernel. -/
def quotientFieldFlagJointCommutatorLift :
    L.quotientFieldFlagClosedObject D m hm K s ⊗
      L.quotientFieldFlagClosedObject D m hm K s ⟶
        (L.quotientFieldFlagJointKernel D m hm K s c hc).object :=
  MultiplicativeCharacterIntersection.commutatorLift
    (TriangularCharacters.characters _ (L.quotientFieldBorelLineBasis D m hm K) c
      (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldFlagClosedInclusion D m hm K s))
      (SchemeLinear.flag_arrays_upper _ _ c _ s hc))

theorem quotientFieldFlagJointCommutatorLift_triangle :
    L.quotientFieldFlagJointCommutatorLift D m hm K s c hc ≫
      (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion =
      ⁅CartesianMonoidalCategory.fst (L.quotientFieldFlagClosedObject D m hm K s)
          (L.quotientFieldFlagClosedObject D m hm K s),
        CartesianMonoidalCategory.snd (L.quotientFieldFlagClosedObject D m hm K s)
          (L.quotientFieldFlagClosedObject D m hm K s)⁆ :=
  MultiplicativeCharacterIntersection.commutatorLift_triangle _

local instance flagJointUTGroup : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N

/-- Regular map to EXISTING UT, without asserting its injectivity. -/
def quotientFieldFlagJointUnitriangularMorphism :
    (L.quotientFieldFlagJointKernel D m hm K s c hc).object ⟶ Unitriangular.object K N :=
  TriangularCharacters.jointUnitriangularMorphism _ _ c _ (SchemeLinear.flag_arrays_upper _ _ c _ s hc)

theorem quotientFieldFlagJointUnitriangularMorphism_group :
    IsMonHom (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) :=
  TriangularCharacters.jointUnitriangularMorphism_isMonHom _ _ c _ (SchemeLinear.flag_arrays_upper _ _ c _ s hc)

/-- Every Scheme recovers both OLD arrays, not just geometric matrices. -/
theorem quotientFieldFlagJointUnitriangularMorphism_arrays
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s c hc).object) :
    (Unitriangular.schemePointsMulEquiv K N X
      (q ≫ L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)).val =
      L.quotientFieldBorelTriangularArrays D m hm K c X
        ((q ≫ (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion) ≫
          L.quotientFieldFlagClosedInclusion D m hm K s) := by
  have he := TriangularCharacters.jointUnitriangularMorphism_points _
    (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) X q
  exact (congrArg Subtype.val he).trans
    (L.quotientFieldFlagDiagonal_arrays D m hm K s c X
      (q ≫ (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion))

/-- The UT factor has EXACTLY the whole representation identity. -/
theorem quotientFieldFlagJointUnitriangularMorphism_identity_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ (L.quotientFieldFlagJointKernel D m hm K s c hc).object) :
    q ≫ L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc = 1 ↔
      ((q ≫ (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion) ≫
        L.quotientFieldFlagClosedInclusion D m hm K s) ≫
          (L.quotientFieldBorelLineRepresentation D m hm K).morphism = 1 := by
  rw [← (Unitriangular.schemePointsMulEquiv K N X).injective.eq_iff,map_one]
  have he := L.quotientFieldFlagJointUnitriangularMorphism_arrays D m hm K s c hc X q
  constructor
  · intro hp
    apply (L.quotientFieldBorelTriangularArrays_identity_iff D m hm K c X _).mp
    exact he.symm.trans (congrArg Subtype.val hp)
  · intro hp
    apply Subtype.ext
    exact he.trans ((L.quotientFieldBorelTriangularArrays_identity_iff D m hm K c X _).mpr hp)

local instance flagJointMorphismGroup :
    IsMonHom (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) :=
  L.quotientFieldFlagJointUnitriangularMorphism_group D m hm K s c hc

/-- Entire kernel of the regular unitriangular factor. -/
abbrev quotientFieldFlagJointTerminalKernel :=
  GroupSchemeKernel.object (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)

local instance flagJointTerminalGroup :
    GrpObj (L.quotientFieldFlagJointTerminalKernel D m hm K s c hc) :=
  GroupSchemeKernel.groupObject (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)
local instance initialFlagJointKernelGroup :
    GrpObj (L.quotientFieldBorelRepresentationKernel D m hm K) :=
  GroupSchemeKernel.groupObject (L.quotientFieldBorelLineRepresentation D m hm K).morphism

/-- The terminal kernel is a whole regular subgroup of same E. -/
def quotientFieldFlagJointTerminalInclusion :
    L.quotientFieldFlagJointTerminalKernel D m hm K s c hc ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm) :=
  GroupSchemeKernel.inclusion (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) ≫
    ((L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion ≫
      L.quotientFieldFlagClosedInclusion D m hm K s)

theorem quotientFieldFlagJointTerminalInclusion_group :
    IsMonHom (L.quotientFieldFlagJointTerminalInclusion D m hm K s c hc) := by
  letI := GroupSchemeKernel.inclusion_isMonHom
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)
  change IsMonHom (GroupSchemeKernel.inclusion
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) ≫
      ((L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion ≫
        L.quotientFieldFlagClosedInclusion D m hm K s))
  infer_instance

theorem quotientFieldFlagJointTerminalInclusion_closed :
    IsClosedImmersion (L.quotientFieldFlagJointTerminalInclusion D m hm K s c hc).left := by
  letI := GroupSchemeKernel.inclusion_closed
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)
  letI := (L.quotientFieldFlagJointKernel D m hm K s c hc).closed
  letI := L.quotientFieldFlagClosedInclusion_closed D m hm K s
  change IsClosedImmersion ((GroupSchemeKernel.inclusion
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)).left ≫
      ((L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion.left ≫
        (L.quotientFieldFlagClosedInclusion D m hm K s).left))
  infer_instance

/-- Whole represented identity gives the representation-kernel equation. -/
theorem quotientFieldFlagJointTerminalInclusion_identity :
    L.quotientFieldFlagJointTerminalInclusion D m hm K s c hc ≫
      (L.quotientFieldBorelLineRepresentation D m hm K).morphism = 1 := by
  have he := (L.quotientFieldFlagJointUnitriangularMorphism_identity_iff D m hm K s c hc _
    (GroupSchemeKernel.inclusion
      (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc))).mp
        (GroupSchemeKernel.inclusion_identity _)
  simpa only [quotientFieldFlagJointTerminalInclusion,Category.assoc] using he

/-- Regular factor to same whole Chevalley representation kernel. -/
def quotientFieldFlagJointTerminalTo :
    L.quotientFieldFlagJointTerminalKernel D m hm K s c hc ⟶
      L.quotientFieldBorelRepresentationKernel D m hm K :=
  GroupSchemeKernel.lift (L.quotientFieldBorelLineRepresentation D m hm K).morphism
    (L.quotientFieldFlagJointTerminalInclusion D m hm K s c hc)
    (L.quotientFieldFlagJointTerminalInclusion_identity D m hm K s c hc)

theorem quotientFieldFlagJointTerminalTo_triangle :
    L.quotientFieldFlagJointTerminalTo D m hm K s c hc ≫
      GroupSchemeKernel.inclusion (L.quotientFieldBorelLineRepresentation D m hm K).morphism =
        L.quotientFieldFlagJointTerminalInclusion D m hm K s c hc :=
  GroupSchemeKernel.lift_inclusion _ _ _

theorem quotientFieldFlagJointTerminalTo_group :
    IsMonHom (L.quotientFieldFlagJointTerminalTo D m hm K s c hc) := by
  letI := L.quotientFieldFlagJointTerminalInclusion_group D m hm K s c hc
  exact GroupSchemeKernel.lift_isMonHom _ _ _

theorem quotientFieldFlagJointTerminalTo_closed :
    IsClosedImmersion (L.quotientFieldFlagJointTerminalTo D m hm K s c hc).left := by
  letI := L.quotientFieldFlagJointTerminalInclusion_closed D m hm K s c hc
  exact GroupSchemeKernel.lift_closed _ _ _

/-- The terminal whole kernel inherits finite closed scheme stages.
The joint kernel and full flag stabilizer still need the UT depth stages. -/
theorem quotientFieldFlagJointTerminalKernel_series :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagJointTerminalKernel D m hm K s c hc) := by
  letI := L.quotientFieldFlagJointTerminalTo_group D m hm K s c hc
  letI := L.quotientFieldFlagJointTerminalTo_closed D m hm K s c hc
  letI : Mono (L.quotientFieldFlagJointTerminalTo D m hm K s c hc) :=
    Over.mono_of_mono_left _
  exact L.quotientFieldBorelRepresentationKernel_subgroup_series D m hm K _
    (L.quotientFieldFlagJointTerminalTo D m hm K s c hc)

omit c hc in
/-- ANY complete flag constructs adapted basis and entire joint kernel. -/
theorem quotientFieldCompleteFlagJointKernel
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s,
      IsClosedImmersion (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion.left ∧
      IsMonHom (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) ∧
      BorelSubgroup.HasSolvableSeries
        (L.quotientFieldFlagJointTerminalKernel D m hm K s c hc) := by
  obtain ⟨N,c,hc⟩ := L.quotientFieldCompleteFlag_basis D m hm K s hs hh hl
  exact ⟨N,c,hc,(L.quotientFieldFlagJointKernel D m hm K s c hc).closed,
    L.quotientFieldFlagJointUnitriangularMorphism_group D m hm K s c hc,
    L.quotientFieldFlagJointTerminalKernel_series D m hm K s c hc⟩

end LocalDensityMass.BasedLattice
