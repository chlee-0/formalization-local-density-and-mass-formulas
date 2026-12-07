import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPair
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Same chart kernel pair with both inverse equations and projections.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance borelChartPairCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelChartPairCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelChartPairCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelChartPairFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelChartPairFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelChartPairFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]





local instance borelChartPairInclusionMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
    (congrArg (fun f => f.left) h)

/-- Same chart over K, retaining the prior whole chart. -/
def quotientFieldBorelChart
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateSource D m hm K i ⟶
      AffineEtaleReduction.affine (A := K) (RepresentationProjectiveCharts.chartRing (k := K) i) :=
  RepresentationProjectiveCharts.orbitChart _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- The whole underlying chart map is EXACTLY the previous morphism. -/
theorem quotientFieldBorelChart_eq_old
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChart D m hm K i).left =
      L.quotientFieldBorelOpenChartMorphism D m hm K i :=
  RepresentationProjectiveCharts.orbitNormalization_eq_old _ _ _ _ i

/-- Every pair with equal whole chart values has a UNIQUE Borel difference. -/
theorem scheme_quotientFieldBorelChart_fibres
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ L.quotientFieldBorelCoordinateSource D m hm K i) :
    p ≫ L.quotientFieldBorelChart D m hm K i =
      q ≫ L.quotientFieldBorelChart D m hm K i ↔
    ∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object,
      h ≫ (L.quotientFieldBorel D m hm K).inclusion =
        (p ≫ RepresentationProjectiveCharts.orbitCoordinateInclusion _ _
          (L.quotientFieldBorelLineRepresentation D m hm K)
          (L.quotientFieldBorelProjectiveVector D m hm K) i)⁻¹ *
        (q ≫ RepresentationProjectiveCharts.orbitCoordinateInclusion _ _
          (L.quotientFieldBorelLineRepresentation D m hm K)
          (L.quotientFieldBorelProjectiveVector D m hm K) i) :=
  RepresentationProjectiveCharts.orbitChart_fibres _ _ _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i X p q

/-- Same product is the chart kernel pair. -/
def quotientFieldBorelChartKernelPairIso
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateSource D m hm K i ⊗
      (L.quotientFieldBorel D m hm K).object ≅
    pullback (L.quotientFieldBorelChart D m hm K i)
      (L.quotientFieldBorelChart D m hm K i) :=
  RepresentationProjectiveCharts.orbitChartKernelPairIso _ _ _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i

/-- Both inverse equations on the complete schemes. -/
theorem quotientFieldBorelChartKernelPairIso_inverses
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChartKernelPairIso D m hm K i).hom ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K i).inv = 𝟙 _ ∧
    (L.quotientFieldBorelChartKernelPairIso D m hm K i).inv ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K i).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- First canonical projection is the product projection. -/
theorem quotientFieldBorelChartKernelPairIso_fst
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChartKernelPairIso D m hm K i).hom ≫
      pullback.fst (L.quotientFieldBorelChart D m hm K i)
        (L.quotientFieldBorelChart D m hm K i) = fst _ _ :=
  RepresentationProjectiveCharts.orbitChartKernelPairIso_fst _ _ _ _ _ _ _ _ i

/-- Second canonical projection is EXACTLY the prior regular right restriction. -/
theorem quotientFieldBorelChartKernelPairIso_snd
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChartKernelPairIso D m hm K i).hom ≫
      pullback.snd (L.quotientFieldBorelChart D m hm K i)
        (L.quotientFieldBorelChart D m hm K i) =
      L.quotientFieldBorelSourceRightAction D m hm K i :=
  RepresentationProjectiveCharts.orbitChartKernelPairIso_snd _ _ _ _ _ _ _ _ i

/-- The inverse Borel coordinate retains the right difference. -/
theorem quotientFieldBorelChartKernelPairIso_difference
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChartKernelPairIso D m hm K i).inv ≫
      (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
    (pullback.fst (L.quotientFieldBorelChart D m hm K i)
        (L.quotientFieldBorelChart D m hm K i) ≫
      RepresentationProjectiveCharts.orbitCoordinateInclusion _ _
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i)⁻¹ *
    (pullback.snd (L.quotientFieldBorelChart D m hm K i)
        (L.quotientFieldBorelChart D m hm K i) ≫
      RepresentationProjectiveCharts.orbitCoordinateInclusion _ _
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i) :=
  RepresentationProjectiveCharts.orbitChartKernelPairIso_difference _ _ _ _ _ _ _ _ i

end LocalDensityMass.BasedLattice
