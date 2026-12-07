import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSymmetricDegrees
import LocalDensityMass.Foundations.FlagVarieties.Families.HomogeneousEvaluation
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
local instance borelSymmetricDegreesCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelSymmetricDegreesCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelSymmetricDegreesCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelSymmetricDegreesFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelSymmetricDegreesFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelSymmetricDegreesFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Intrinsic GradedAlgebra on the Chevalley carrier's dual symmetric algebra. -/
@[instance_reducible]
def quotientFieldBorelSymmetricGradedAlgebra :
    GradedAlgebra (RepresentationProjectiveCharts.symmetricDegree (k := K)
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :=
  RepresentationProjectiveCharts.symmetricGradedAlgebra (L.quotientFieldBorelLineBasis D m hm K)

/-- Intrinsic symmetric degree yields the same old chart homogeneous numerator formula. -/
theorem quotientFieldBorelChart_symmetric_homogeneous
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (x : SymmetricAlgebra K (Module.Dual K (L.quotientFieldBorelLineIndex D m hm K → K)))
    {d : ℕ} (hx : x ∈ RepresentationProjectiveCharts.symmetricDegree (k := K) d) :
    AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (Ideal.Quotient.mkₐ K (RepresentationProjectiveCharts.chartIdeal (k := K) i)
        (RepresentationProjectiveCharts.dualSymmetricEquiv (L.quotientFieldBorelLineBasis D m hm K) x)) =
      algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i)
        (RepresentationProjectiveCharts.symmetricCoordinateEvaluation (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelHomogeneousCoefficients D m hm K) x) *
        (PrimitiveProjectiveChart.inverse
          (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i)
            ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i))
          (IsLocalization.Away.algebraMap_isUnit _))^d := by
  have hp := (RepresentationProjectiveCharts.dualSymmetricEquiv_homogeneous_iff
    (L.quotientFieldBorelLineBasis D m hm K) d x).mpr hx
  refine (L.quotientFieldBorelChart_homogeneous D m hm K i _ hp).trans ?_
  have he := congrArg (fun f : SymmetricAlgebra K (Module.Dual K
    (L.quotientFieldBorelLineIndex D m hm K → K)) →ₐ[K]
      NaiveOrthogonal.globalRing ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) => f x)
    (RepresentationProjectiveCharts.symmetricCoordinateEvaluation_triangle
      (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelHomogeneousCoefficients D m hm K))
  exact congrArg (fun a => algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i) a *
    (PrimitiveProjectiveChart.inverse
      (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i)
        ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i))
      (IsLocalization.Away.algebraMap_isUnit _))^d) he

/-- Denominator clearing retains the same whole intrinsic symmetric numerator. -/
theorem quotientFieldBorelChart_symmetric_homogeneous_clear
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (x : SymmetricAlgebra K (Module.Dual K (L.quotientFieldBorelLineIndex D m hm K → K)))
    {d : ℕ} (hx : x ∈ RepresentationProjectiveCharts.symmetricDegree (k := K) d) :
    (algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i)
      ((L.quotientFieldBorelHomogeneousCoefficients D m hm K) i))^d *
      AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
        (Ideal.Quotient.mkₐ K (RepresentationProjectiveCharts.chartIdeal (k := K) i)
          (RepresentationProjectiveCharts.dualSymmetricEquiv (L.quotientFieldBorelLineBasis D m hm K) x)) =
      algebraMap _ (L.quotientFieldBorelChartLocalization D m hm K i)
        (RepresentationProjectiveCharts.symmetricCoordinateEvaluation (L.quotientFieldBorelLineBasis D m hm K)
          (L.quotientFieldBorelHomogeneousCoefficients D m hm K) x) := by
  rw [L.quotientFieldBorelChart_symmetric_homogeneous D m hm K i x hx,
    mul_left_comm,← mul_pow,PrimitiveProjectiveChart.mul_inverse,one_pow,mul_one]

end LocalDensityMass.BasedLattice
