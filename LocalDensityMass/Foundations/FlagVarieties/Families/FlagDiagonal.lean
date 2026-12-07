import LocalDensityMass.Foundations.FlagVarieties.Families.FlagGroup
import LocalDensityMass.Foundations.FlagVarieties.SchemeFlagDiagonal

/-! Regular diagonal GL1 characters and entire kernels for the
same complete-flag stabilizers. No faithfulness or image geometry
premise is introduced; finite scheme series remain a separate obligation. -/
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
local instance flagDiagonalSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagDiagonalSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagDiagonalSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance flagDiagonalSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagDiagonalSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagDiagonalSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance flagDiagonalSourceGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

local instance flagDiagonalSourceClosedGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

local instance flagDiagonalSourceInclusionGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsMonHom (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  L.quotientFieldFlagClosedInclusion_group D m hm K s

local instance flagDiagonalScalarGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {N : ℕ} (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)

omit hc in
/-- Both restricted arrays are exactly the OLD any-basis arrays. -/
theorem quotientFieldFlagDiagonal_arrays
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    TriangularCharacters.arrays _ (L.quotientFieldBorelLineBasis D m hm K) c
      (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldFlagClosedInclusion D m hm K s)) X p =
      L.quotientFieldBorelTriangularArrays D m hm K c X
        (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s) :=
  SchemeLinear.flag_arrays_restrict _ _ c _ s X p

/-- Regular diagonal character of same entire flag group. -/
def quotientFieldFlagDiagonalCharacter (i : Fin N) :
    L.quotientFieldFlagClosedObject D m hm K s ⟶ Unitriangular.glObject K 1 :=
  TriangularCharacters.character _ (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) i

theorem quotientFieldFlagDiagonalCharacter_group (i : Fin N) :
    IsMonHom (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) :=
  TriangularCharacters.character_isMonHom _ _ _ _ _ i

/-- Both array coefficients are the character and inverse unit values,
over the entire Gamma(X), even for nonaffine or nonreduced X. -/
theorem quotientFieldFlagDiagonalCharacter_arrays (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    let a := RepresentationProjectiveCharts.scalarUnitEquiv X
      (p ≫ L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i)
    a.val = (L.quotientFieldBorelTriangularArrays D m hm K c X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).matrix i i ∧
    (a⁻¹).val = (L.quotientFieldBorelTriangularArrays D m hm K c X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).inverse i i := by
  dsimp only
  have he := TriangularCharacters.character_on_tests _
    (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) i X p
  change RepresentationProjectiveCharts.scalarUnitEquiv X
    (p ≫ L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) = _ at he
  rw [he]
  constructor
  · change (TriangularCharacters.arrays _ _ c _ X p).matrix i i = _
    exact congrArg (fun a => a.matrix i i) (L.quotientFieldFlagDiagonal_arrays D m hm K s c X p)
  · change (TriangularCharacters.arrays _ _ c _ X p).inverse i i = _
    exact congrArg (fun a => a.inverse i i) (L.quotientFieldFlagDiagonal_arrays D m hm K s c X p)

local instance flagDiagonalCharacterGroup (i : Fin N) :
    IsMonHom (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) :=
  L.quotientFieldFlagDiagonalCharacter_group D m hm K s c hc i

/-- Unit pullback of the regular character. -/
abbrev quotientFieldFlagDiagonalKernel (i : Fin N) :=
  GroupSchemeKernel.object (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i)

def quotientFieldFlagDiagonalKernelGroup (i : Fin N) :
    GrpObj (L.quotientFieldFlagDiagonalKernel D m hm K s c hc i) :=
  GroupSchemeKernel.groupObject _

theorem quotientFieldFlagDiagonalKernel_closed (i : Fin N) :
    IsClosedImmersion (GroupSchemeKernel.inclusion
      (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i)).left :=
  GroupSchemeKernel.inclusion_closed _

/-- Every represented diagonal equation gives a UNIQUE whole regular
lift, including infinitesimal and empty tests. -/
theorem quotientFieldFlagDiagonalKernel_lift_iff (i : Fin N)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    (∃! q : X ⟶ L.quotientFieldFlagDiagonalKernel D m hm K s c hc i,
      q ≫ GroupSchemeKernel.inclusion
        (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) = p) ↔
    (L.quotientFieldBorelTriangularArrays D m hm K c X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).matrix i i = 1 := by
  have he := TriangularCharacters.kernel_lift_iff _
    (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) i X p
  have ha := L.quotientFieldFlagDiagonal_arrays D m hm K s c X p
  exact he.trans (congrArg (fun a => a.matrix i i = 1) ha).to_iff

/-- Whole regular universal commutator factors through the diagonal kernel with its exact inclusion triangle. -/
def quotientFieldFlagDiagonalCommutatorLift (i : Fin N) :
    L.quotientFieldFlagClosedObject D m hm K s ⊗
      L.quotientFieldFlagClosedObject D m hm K s ⟶
        L.quotientFieldFlagDiagonalKernel D m hm K s c hc i :=
  TriangularCharacters.commutatorLift _ _ c _ (SchemeLinear.flag_arrays_upper _ _ c _ s hc) i

theorem quotientFieldFlagDiagonalCommutatorLift_triangle (i : Fin N) :
    L.quotientFieldFlagDiagonalCommutatorLift D m hm K s c hc i ≫
      GroupSchemeKernel.inclusion (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) =
      ⁅CartesianMonoidalCategory.fst (L.quotientFieldFlagClosedObject D m hm K s)
          (L.quotientFieldFlagClosedObject D m hm K s),
        CartesianMonoidalCategory.snd (L.quotientFieldFlagClosedObject D m hm K s)
          (L.quotientFieldFlagClosedObject D m hm K s)⁆ :=
  TriangularCharacters.commutatorLift_inclusion _ _ _ _ _ i

include hc in
/-- Both arrays of every flag commutator are
unitriangular. A single diagonal kernel is not identified with their joint kernel. -/
theorem quotientFieldFlagCommutator_unitriangular
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ L.quotientFieldFlagClosedObject D m hm K s) :
    Unitriangular.entries (L.quotientFieldBorelTriangularArrays D m hm K c X
      (⁅p,q⁆ ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).matrix ∧
    Unitriangular.entries (L.quotientFieldBorelTriangularArrays D m hm K c X
      (⁅p,q⁆ ≫ L.quotientFieldFlagClosedInclusion D m hm K s)).inverse := by
  have he := TriangularCharacters.commutator_unitriangular _
    (L.quotientFieldBorelLineBasis D m hm K) c
    (SchemeLinear.restrictRepresentation _ (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldFlagClosedInclusion D m hm K s))
    (SchemeLinear.flag_arrays_upper _ _ c _ s hc) X p q
  have ha := L.quotientFieldFlagDiagonal_arrays D m hm K s c X ⁅p,q⁆
  exact (congrArg (fun a => Unitriangular.entries a.matrix ∧ Unitriangular.entries a.inverse) ha) ▸ he

omit c hc in
/-- ANY complete flag constructs its adapted basis and
regular character family. No basis or triangularity premise is supplied. -/
theorem quotientFieldCompleteFlagDiagonal_characters
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
    ∃ hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s,
      ∀ i : Fin N, IsMonHom (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i) ∧
        IsClosedImmersion (GroupSchemeKernel.inclusion
          (L.quotientFieldFlagDiagonalCharacter D m hm K s c hc i)).left := by
  obtain ⟨N,c,hc⟩ := L.quotientFieldCompleteFlag_basis D m hm K s hs hh hl
  exact ⟨N,c,hc,fun i => ⟨L.quotientFieldFlagDiagonalCharacter_group D m hm K s c hc i,
    L.quotientFieldFlagDiagonalKernel_closed D m hm K s c hc i⟩⟩

end LocalDensityMass.BasedLattice
