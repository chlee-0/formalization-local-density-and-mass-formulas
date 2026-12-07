import LocalDensityMass.Foundations.GroupSchemes.ProjectiveHomogeneousEvaluation
import LocalDensityMass.Foundations.FlagVarieties.Charts.ProjectiveCharts
/-! Same Borel localized quotient chart maps and exact common-chart fibres. -/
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
local instance borelHomogeneousEvalCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelHomogeneousEvalCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelHomogeneousEvalCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelHomogeneousEvalFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelHomogeneousEvalFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelHomogeneousEvalFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- The universal coefficient vector, with its coordinate-ring type explicit. -/
abbrev quotientFieldBorelHomogeneousCoefficients : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)) → NaiveOrthogonal.globalRing ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) :=
  RepresentationOrbit.coefficients
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm))
  (L.quotientFieldBorelLineBasis D m hm K)
  (L.quotientFieldBorelLineRepresentation D m hm K)
  (L.quotientFieldBorelProjectiveVector D m hm K)

/-- Same chart on every homogeneous numerator. -/
theorem quotientFieldBorelChart_homogeneous (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (p : MvPolynomial (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (Ideal.Quotient.mkₐ K (RepresentationProjectiveCharts.chartIdeal (k := K) i) p) =
      algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) (MvPolynomial.aeval (L.quotientFieldBorelHomogeneousCoefficients D m hm K) p) * (PrimitiveProjectiveChart.inverse (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i)) (IsLocalization.Away.algebraMap_isUnit _))^d := by
  simpa only [quotientFieldBorelHomogeneousCoefficients,quotientFieldBorelChartMorphism,RepresentationProjectiveCharts.orbitChartMorphism,
    AffineEtaleReduction.coordinates_affineMap] using
    RepresentationProjectiveCharts.orbitChart_homogeneous _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i p hp

/-- Whole numerator after denominator clearing. -/
theorem quotientFieldBorelChart_homogeneous_clear (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (p : MvPolynomial (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i))^d * AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (Ideal.Quotient.mkₐ K (RepresentationProjectiveCharts.chartIdeal (k := K) i) p) =
      algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) (MvPolynomial.aeval (L.quotientFieldBorelHomogeneousCoefficients D m hm K) p) := by
  simpa only [quotientFieldBorelHomogeneousCoefficients,quotientFieldBorelChartMorphism,RepresentationProjectiveCharts.orbitChartMorphism,
    AffineEtaleReduction.coordinates_affineMap] using
    RepresentationProjectiveCharts.orbitChart_homogeneous_clear _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i p hp

/-- Every receiving algebra map,including zero/nonreduced rings,on same chart. -/
theorem quotientFieldBorelChart_homogeneous_natural
    {R : Type u} [CommRing R] [Algebra K R] (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (f : L.quotientFieldBorelChartLocalization D m hm K i →ₐ[K] R)
    (p : MvPolynomial (Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    f (AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (Ideal.Quotient.mkₐ K (RepresentationProjectiveCharts.chartIdeal (k := K) i) p)) =
      MvPolynomial.aeval (fun l => f (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) l))) p *
        (PrimitiveProjectiveChart.inverse (f (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i)))
          ((IsLocalization.Away.algebraMap_isUnit _).map f.toRingHom))^d := by
  simpa only [quotientFieldBorelHomogeneousCoefficients,quotientFieldBorelChartMorphism,RepresentationProjectiveCharts.orbitChartMorphism,
    AffineEtaleReduction.coordinates_affineMap] using
    RepresentationProjectiveCharts.orbitChart_homogeneous_natural _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i f p hp

end LocalDensityMass.BasedLattice
