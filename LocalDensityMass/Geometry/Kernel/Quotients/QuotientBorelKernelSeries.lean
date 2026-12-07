import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelRepresentationKernel
import LocalDensityMass.Foundations.Unipotence.ClosedSubgroupSolvableSeries

/-! A finite closed normal series for the entire Chevalley representation kernel, restricted from the same Borel. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance kernelSeriesCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance kernelSeriesCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance kernelSeriesCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2
variable (K : Type u) [Field K] [Algebra κ K]
local instance kernelSeriesFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance kernelSeriesFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance kernelSeriesFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2
variable [IsAlgClosed K]
local instance kernelSeriesGLGroup : GrpObj
    (Unitriangular.glObject K (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  NaiveOrthogonal.groupObject 0

local instance kernelSeriesGroup : GrpObj
    (L.quotientFieldBorelRepresentationKernel D m hm K) :=
  GroupSchemeKernel.groupObject (L.quotientFieldBorelLineRepresentation D m hm K).morphism

/-- The entire kernel has a closed solvable series.
No smoothness, reducedness, faithfulness, or supplied point-series premise. -/
theorem quotientFieldBorelRepresentationKernel_series :
    BorelSubgroup.HasSolvableSeries (L.quotientFieldBorelRepresentationKernel D m hm K) := by
  letI := L.quotientFieldBorelRepresentationKernelToBorel_group D m hm K
  letI := L.quotientFieldBorelRepresentationKernelToBorel_closed D m hm K
  letI : Mono (L.quotientFieldBorelRepresentationKernelToBorel D m hm K) :=
    Over.mono_of_mono_left _
  exact (L.quotientFieldBorel D m hm K).series.of_mono
    (L.quotientFieldBorelRepresentationKernelToBorel D m hm K)

/-- Every group Mono into same whole kernel inherits closed scheme stages. This is stronger than a point-subgroup conclusion. -/
theorem quotientFieldBorelRepresentationKernel_subgroup_series
    (S : Over (NaiveOrthogonal.Base (A := K))) [GrpObj S]
    (f : S ⟶ L.quotientFieldBorelRepresentationKernel D m hm K)
    [IsMonHom f] [Mono f] : BorelSubgroup.HasSolvableSeries S :=
  (L.quotientFieldBorelRepresentationKernel_series D m hm K).of_mono f

end LocalDensityMass.BasedLattice
