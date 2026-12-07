import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphPivotCover
import LocalDensityMass.Foundations.FlatDescent.GraphChartMorphismDescent

/-! Whole regular descent on the same group times its graph chart.
The full action on the glued graph scheme and its laws remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))


attribute [local instance] graphParameterProductAffine

/-- Both operators give the same whole output on every pivot overlap. -/
theorem quotientFieldGraphPermutedPivot_compatible (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ)
    (q : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d τ)
    (h : p ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ =
      q ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d τ) :
    p ≫ L.quotientFieldGraphPermutedPivotToGlued D m hm K W d σ =
      q ≫ L.quotientFieldGraphPermutedPivotToGlued D m hm K W d τ := by
  have hp := L.quotientFieldGraphPermutedPivotSender_image D m hm K W d σ X p
  have hq := L.quotientFieldGraphPermutedPivotSender_image D m hm K W d τ X q
  have hfst := congrArg (fun z => z ≫ fst _ _) h
  have hsnd := congrArg (fun z => z ≫ snd _ _) h
  simp only [Category.assoc] at hfst hsnd
  rw [hfst,hsnd] at hp
  simp only [quotientFieldGraphPermutedPivotToGlued,← Category.assoc]
  change (p ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) =
    (q ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d τ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) τ)
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr (hp.symm.trans hq)

attribute [local instance] quotientFieldGraphPermutedPivotInclusion_open

/-- Whole regular transform on the E times graph chart. -/
def quotientFieldGraphChartTransform (d : Bool) :
    L.quotientFieldGraphParameterProduct D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  GraphChartMorphismDescent.glue
    (L.quotientFieldGraphPermutedPivotObject D m hm K W d)
    (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d)
    (L.quotientFieldGraphPermutedPivotToGlued D m hm K W d)
    (L.quotientFieldGraphPermutedPivot_cover D m hm K W d)
    (L.quotientFieldGraphPermutedPivot_compatible D m hm K W d)

/-- Every regular pivot sender is the exact restriction of the whole morphism. -/
theorem quotientFieldGraphChartTransform_restrict (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫
      L.quotientFieldGraphChartTransform D m hm K W d =
      L.quotientFieldGraphPermutedPivotToGlued D m hm K W d σ :=
  GraphChartMorphismDescent.inclusion_glue _ _ _ _ _ σ

/-- Uniqueness for whole regular maps with the same local restrictions. -/
theorem quotientFieldGraphChartTransform_unique (d : Bool)
    (g : L.quotientFieldGraphParameterProduct D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K))
    (hg : ∀ σ : L.quotientFieldGraphCoordinatePerm D m hm K W,
      L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ g =
        L.quotientFieldGraphPermutedPivotToGlued D m hm K W d σ) :
    g = L.quotientFieldGraphChartTransform D m hm K W d :=
  GraphChartMorphismDescent.glue_unique _ _ _ _ _ g hg

/-- Every Scheme test factors through its whole pivot open with exactly the old local value. -/
theorem quotientFieldGraphChartTransform_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (z : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ) :
    (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ) ≫
      L.quotientFieldGraphChartTransform D m hm K W d =
    (z ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) := by
  rw [Category.assoc,L.quotientFieldGraphChartTransform_restrict]
  rfl

/-- Pulling back the finite pivot family covers every whole Scheme test. -/
def quotientFieldGraphChartTransformTestCover (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W) : X.left.OpenCover :=
  GraphChartMorphismDescent.testCover
    (L.quotientFieldGraphPermutedPivotObject D m hm K W d)
    (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d)
    (L.quotientFieldGraphPermutedPivot_cover D m hm K W d) X x

abbrev quotientFieldGraphChartTransformTestPiece (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  GraphChartMorphismDescent.testPiece
    (L.quotientFieldGraphPermutedPivotObject D m hm K W d)
    (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d)
    (L.quotientFieldGraphPermutedPivot_cover D m hm K W d) X x σ

def quotientFieldGraphChartTransformTestInclusion (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphChartTransformTestPiece D m hm K W d X x σ ⟶ X :=
  GraphChartMorphismDescent.testInclusion _ _ _ X x σ

def quotientFieldGraphChartTransformTestToPivot (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphChartTransformTestPiece D m hm K W d X x σ ⟶
      L.quotientFieldGraphPermutedPivotObject D m hm K W d σ :=
  GraphChartMorphismDescent.testToOpen _ _ _ X x σ

/-- Exact parameter triangle on every pullback piece. -/
theorem quotientFieldGraphChartTransformTest_fac (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphChartTransformTestToPivot D m hm K W d X x σ ≫
      L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ =
    L.quotientFieldGraphChartTransformTestInclusion D m hm K W d X x σ ≫ x :=
  GraphChartMorphismDescent.testToOpen_fac _ _ _ X x σ

/-- Local value of the whole regular map on the cover of ANY Scheme test. -/
theorem quotientFieldGraphChartTransformTest_value (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphChartTransformTestInclusion D m hm K W d X x σ ≫ x ≫
      L.quotientFieldGraphChartTransform D m hm K W d =
    L.quotientFieldGraphChartTransformTestToPivot D m hm K W d X x σ ≫
      L.quotientFieldGraphPermutedPivotToGlued D m hm K W d σ :=
  GraphChartMorphismDescent.glue_testCover _ _ _ _ _ X x σ

/-- Both old operators transport the entire scalar graph on each test-cover piece. -/
theorem quotientFieldGraphChartTransformTest_image (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    let Y := L.quotientFieldGraphChartTransformTestPiece D m hm K W d X x σ
    let e := L.quotientFieldGraphChartTransformTestInclusion D m hm K W d X x σ
    let z := L.quotientFieldGraphChartTransformTestToPivot D m hm K W d X x σ
    (L.quotientFieldSubspaceGraph D m hm K W Y (e ≫ x ≫ snd _ _)).map
      (L.quotientFieldFlagOperator D m hm K Y (e ≫ x ≫ fst _ _) d) =
    SubspaceGraphChart.scalarGraph (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) (NaiveOrthogonal.globalRing Y)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ)) := by
  dsimp only
  have hi := L.quotientFieldGraphPermutedPivotSender_image D m hm K W d σ
    (L.quotientFieldGraphChartTransformTestPiece D m hm K W d X x σ)
    (L.quotientFieldGraphChartTransformTestToPivot D m hm K W d X x σ)
  have hf := L.quotientFieldGraphChartTransformTest_fac D m hm K W d X x σ
  rw [← Category.assoc _ _ (snd _ _),← Category.assoc _ _ (fst _ _),hf] at hi
  simpa only [Category.assoc] using hi

end LocalDensityMass.BasedLattice
