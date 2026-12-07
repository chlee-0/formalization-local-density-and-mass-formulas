import LocalDensityMass.Foundations.FlagVarieties.Families.FlagDiagonal
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelKernelSeries
import LocalDensityMass.Geometry.Kernel.SchemeKernel.SchemeFlagJointKernel
import LocalDensityMass.Foundations.Unipotence.UnitriangularPreimageSeries
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelFlagJointKernel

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
local instance flagSeriesSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance flagSeriesSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance flagSeriesSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance flagSeriesSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance flagSeriesSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance flagSeriesSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance flagSeriesSourceGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

local instance flagSeriesSourceClosedGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
  SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s

local instance flagSeriesSourceInclusionGroup
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsMonHom (L.quotientFieldFlagClosedInclusion D m hm K s) :=
  L.quotientFieldFlagClosedInclusion_group D m hm K s

local instance flagSeriesScalarGroup : GrpObj (Unitriangular.glObject K 1) :=
  NaiveOrthogonal.groupObject 0

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {N : ℕ} (c : Module.Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (hc : ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈ s)

local instance flagSeriesKernelGroup :
    GrpObj (L.quotientFieldFlagJointKernel D m hm K s c hc).object :=
  (L.quotientFieldFlagJointKernel D m hm K s c hc).group
local instance flagSeriesKernelInclusionGroup :
    IsMonHom (L.quotientFieldFlagJointKernel D m hm K s c hc).inclusion :=
  (L.quotientFieldFlagJointKernel D m hm K s c hc).isMonHom

local instance flagSeriesUT : GrpObj (Unitriangular.object K N) := Unitriangular.groupObject K N
local instance flagSeriesUTMap : IsMonHom
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc) :=
  L.quotientFieldFlagJointUnitriangularMorphism_group D m hm K s c hc
local instance flagSeriesTerminal : GrpObj
    (L.quotientFieldFlagJointTerminalKernel D m hm K s c hc) :=
  GroupSchemeKernel.groupObject (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)

/-- Entire joint diagonal kernel has a finite closed series.
The UT map is not assumed faithful, Mono, smooth or point-surjective. -/
theorem quotientFieldFlagJointKernel_series :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagJointKernel D m hm K s c hc).object :=
  Unitriangular.Preimage.series
    (L.quotientFieldFlagJointUnitriangularMorphism D m hm K s c hc)
    (L.quotientFieldFlagJointTerminalKernel_series D m hm K s c hc)

include c hc in
/-- A prefix-adapted basis supplies the full flag-group series. -/
theorem quotientFieldFlagClosedObject_series_of_basis :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagClosedObject D m hm K s) := by
  let J := L.quotientFieldFlagJointKernel D m hm K s c hc
  letI : IsClosedImmersion J.inclusion.left := J.closed
  apply BorelSubgroup.HasSolvableSeries.step J.inclusion
  · exact L.quotientFieldFlagJointKernel_normal D m hm K s c hc
  · intro X x y
    refine ⟨CartesianMonoidalCategory.lift x y ≫
      L.quotientFieldFlagJointCommutatorLift D m hm K s c hc,?_⟩
    rw [Category.assoc,L.quotientFieldFlagJointCommutatorLift_triangle]
    simp only [commutatorElement_def,MonObj.comp_mul,GrpObj.comp_inv,
      Category.assoc,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
  · exact L.quotientFieldFlagJointKernel_series D m hm K s c hc

omit c hc in
/-- ANY COMPLETE base-field flag constructs its adapted basis and an
finite closed group series of the same entire coefficient scheme. -/
theorem quotientFieldCompleteFlagClosedObject_series
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFlagClosedObject D m hm K s) := by
  obtain ⟨N,c,hc⟩ := L.quotientFieldCompleteFlag_basis D m hm K s hs hh hl
  exact L.quotientFieldFlagClosedObject_series_of_basis D m hm K s c hc

omit c hc in
/-- Any group Mono into this same whole complete-flag stabilizer inherits
scheme stages. No reducedness or smoothness assumption is introduced. -/
theorem quotientFieldCompleteFlag_subgroup_series
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤)
    {H : Over (NaiveOrthogonal.Base (A := K))} [GrpObj H]
    (j : H ⟶ L.quotientFieldFlagClosedObject D m hm K s) [IsMonHom j] [Mono j] :
    BorelSubgroup.HasSolvableSeries H :=
  (L.quotientFieldCompleteFlagClosedObject_series D m hm K s hs hh hl).of_mono j

end LocalDensityMass.BasedLattice
