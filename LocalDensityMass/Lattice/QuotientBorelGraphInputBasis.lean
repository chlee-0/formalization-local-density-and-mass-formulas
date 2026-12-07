import LocalDensityMass.Lattice.SubspaceGraphInputBasis
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphChartDescent

/-! Same operators, every input basis, exact whole-family transforms. -/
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

abbrev quotientFieldGraphInputBasis := Module.Basis
  (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (SubspaceGraphChart.complement W))) K
  (L.quotientFieldBorelLineIndex D m hm K → K)

variable (c : L.quotientFieldGraphInputBasis D m hm K W)

/-- Same universal operator, with only its INPUT coordinates changed. -/
def quotientFieldGraphInputMatrix (d : Bool) :=
  L.quotientFieldGraphUniversalMatrix D m hm K W d *
    (SubspaceGraphChart.basisMatrix c (L.quotientFieldSubspaceGraphBasis D m hm K W)).map
      (algebraMap K (NaiveOrthogonal.globalRing
        (L.quotientFieldGraphParameterProduct D m hm K W)))

/-- A left inverse is derived from both OLD arrays and the input basis. -/
theorem quotientFieldGraphInputMatrix_left_inverse (d : Bool) :
    ((SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c).map
      (algebraMap K (NaiveOrthogonal.globalRing
        (L.quotientFieldGraphParameterProduct D m hm K W))) *
      L.quotientFieldGraphUniversalMatrix D m hm K W (!d)) *
        L.quotientFieldGraphInputMatrix D m hm K W c d = 1 :=
  SubspaceGraphChart.input_basis_inverse _ c _ _ _
    (L.quotientFieldGraphUniversalMatrix_inverse D m hm K W d)

/-- Every Scheme evaluation is the same operator between the specified input and old output bases. -/
theorem quotientFieldGraphInputMatrix_evaluation
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (t : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W) (d : Bool) :
    (L.quotientFieldGraphInputMatrix D m hm K W c d).map (NaiveOrthogonal.globalPullback t) =
      LinearMap.toMatrix (c.baseChange (NaiveOrthogonal.globalRing X))
        ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange (NaiveOrthogonal.globalRing X))
        (L.quotientFieldFlagOperator D m hm K X (t ≫ fst _ _) d) := by
  rw [SubspaceGraphChart.toMatrix_input_basis]
  have hM := L.quotientFieldGraphMatrix_precompose D m hm K W t (fst _ _) d
  have hC := SubspaceGraphChart.basisMatrix_evaluation (NaiveOrthogonal.globalPullback t)
    c (L.quotientFieldSubspaceGraphBasis D m hm K W)
  dsimp only [quotientFieldGraphInputMatrix]
  have he (M N : Matrix (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (SubspaceGraphChart.complement W))) (NaiveOrthogonal.globalRing
      (L.quotientFieldGraphParameterProduct D m hm K W))) :
      (M * N).map (NaiveOrthogonal.globalPullback t) =
        M.map (NaiveOrthogonal.globalPullback t) * N.map (NaiveOrthogonal.globalPullback t) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
  rw [he,hC]
  dsimp only [quotientFieldGraphUniversalMatrix,quotientFieldGraphMatrix] at hM ⊢
  rw [← hM]

/-- The finite family of determinant localizations of same product. -/
abbrev quotientFieldGraphInputPivotObject (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  SubspaceGraphChart.pivotObject (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)

def quotientFieldGraphInputPivotInclusion (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputPivotObject D m hm K W c d σ ⟶
      L.quotientFieldGraphParameterProduct D m hm K W :=
  SubspaceGraphChart.pivotInclusion (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) ≫
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv

theorem quotientFieldGraphInputPivotInclusion_open (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    IsOpenImmersion (L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ).left := by
  letI := SubspaceGraphChart.pivotInclusion_open (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)
  letI : IsOpenImmersion
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv.left := by
    change IsOpenImmersion (L.quotientFieldGraphParameterProduct D m hm K W).left.isoSpec.inv
    infer_instance
  change IsOpenImmersion (_ ≫ _)
  infer_instance

/-- The finite pivot family covers all points of same product. -/
theorem quotientFieldGraphInputPivot_cover (d : Bool)
    (x : (L.quotientFieldGraphParameterProduct D m hm K W).left) :
    ∃ (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
      (y : (L.quotientFieldGraphInputPivotObject D m hm K W c d σ).left),
        (L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ).left y = x := by
  let a := ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)
  obtain ⟨σ,y,hy⟩ := SubspaceGraphChart.permutedPivotInclusion_cover
    (L.quotientFieldGraphInputMatrix D m hm K W c d)
    (((SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c).map (algebraMap K _) * L.quotientFieldGraphUniversalMatrix D m hm K W (!d)))
    (L.quotientFieldGraphInputMatrix_left_inverse D m hm K W c d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) (a.hom.left x)
  refine ⟨σ,y,?_⟩
  change a.inv.left ((SubspaceGraphChart.pivotInclusion (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)).left y) = x
  rw [hy]
  exact congrArg (fun f => f.left x) a.hom_inv_id

/-- Genuine regular graph sender to the coordinate-permuted receiving chart. -/
def quotientFieldGraphInputPivotSender (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputPivotObject D m hm K W c d σ ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.pivotMorphism _ _

/-- Whole regular local map into the same existing glued graph object. -/
def quotientFieldGraphInputPivotToGlued (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputPivotObject D m hm K W c d σ ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  L.quotientFieldGraphInputPivotSender D m hm K W c d σ ≫
    SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ)

/-- The universal coefficients evaluate to both OLD parameters on every Scheme. -/
theorem quotientFieldGraphInputPivot_parameters (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ) :
    let f := NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
      (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
      (L.quotientFieldGraphUniversalCoordinates D m hm K W))
    (L.quotientFieldGraphInputMatrix D m hm K W c d).map f =
      LinearMap.toMatrix (c.baseChange (NaiveOrthogonal.globalRing X))
        ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange (NaiveOrthogonal.globalRing X))
        (L.quotientFieldFlagOperator D m hm K X
          (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) d) ∧
    (L.quotientFieldGraphUniversalCoordinates D m hm K W).map f =
      SubspaceGraphChart.coordinates
        (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) := by
  let t := z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ
  have htri : t ≫ (ComponentAffine.globalIso
      (L.quotientFieldGraphParameterProduct D m hm K W)).hom =
      z ≫ SubspaceGraphChart.pivotInclusion (k := K)
        (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
        (L.quotientFieldGraphUniversalCoordinates D m hm K W) := by
    simp only [t,quotientFieldGraphInputPivotInclusion,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
  have hf := RepresentationProjectiveCharts.globalIso_coordinates
    (L.quotientFieldGraphParameterProduct D m hm K W) t
  rw [htri] at hf
  dsimp only
  rw [hf]
  constructor
  · exact L.quotientFieldGraphInputMatrix_evaluation D m hm K W c X t d
  · dsimp only [quotientFieldGraphUniversalCoordinates]
    rw [← SubspaceGraphChart.coordinates_precompose t (snd _ _)]
    rfl

/-- Every finite pivot-open test has the moving determinant unit. -/
theorem quotientFieldGraphInputPivot_test_unit (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ) :
    IsUnit (SubspaceGraphChart.pivot (SubspaceGraphChart.permutedMatrix σ
      (LinearMap.toMatrix (c.baseChange (NaiveOrthogonal.globalRing X))
        ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange (NaiveOrthogonal.globalRing X))
        (L.quotientFieldFlagOperator D m hm K X
          (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) d)))
      (SubspaceGraphChart.coordinates
        (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _))).det := by
  have hu := SubspaceGraphChart.pivot_test_unit
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) X z
  rw [SubspaceGraphChart.permutedMatrix_map,
    (L.quotientFieldGraphInputPivot_parameters D m hm K W c d σ X z).1,
    (L.quotientFieldGraphInputPivot_parameters D m hm K W c d σ X z).2] at hu
  exact hu

/-- Exact regular receiving coordinates for both old operators on every Scheme. -/
theorem quotientFieldGraphInputPivotSender_coordinates (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ) :
    SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) =
      SubspaceGraphChart.transform (SubspaceGraphChart.permutedMatrix σ
        (LinearMap.toMatrix (c.baseChange (NaiveOrthogonal.globalRing X))
          ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange (NaiveOrthogonal.globalRing X))
          (L.quotientFieldFlagOperator D m hm K X
            (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) d)))
        (SubspaceGraphChart.coordinates
          (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _)) := by
  have h : SubspaceGraphChart.coordinates
      (z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) =
      SubspaceGraphChart.transform
        ((SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d)).map
          (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
            (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
            (L.quotientFieldGraphUniversalCoordinates D m hm K W))))
        ((L.quotientFieldGraphUniversalCoordinates D m hm K W).map
          (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
            (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphInputMatrix D m hm K W c d))
            (L.quotientFieldGraphUniversalCoordinates D m hm K W)))) := by
    rw [SubspaceGraphChart.pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
      SmoothSchemeCenterFactorization.coordinates_postcompose]
    exact SubspaceGraphChart.pivotMorphism_coordinates _ _ X z
  rw [SubspaceGraphChart.permutedMatrix_map,
    (L.quotientFieldGraphInputPivot_parameters D m hm K W c d σ X z).1,
    (L.quotientFieldGraphInputPivot_parameters D m hm K W c d σ X z).2] at h
  exact h

/-- The whole scalar graph has its entire image in the receiving basis. -/
theorem quotientFieldGraphInputPivotSender_image (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ) :
    (SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates
      (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _))).map
        (L.quotientFieldFlagOperator D m hm K X
          (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) d) =
    SubspaceGraphChart.scalarGraph (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ)) := by
  rw [L.quotientFieldGraphInputPivotSender_coordinates D m hm K W c d σ X z]
  have hu := L.quotientFieldGraphInputPivot_test_unit D m hm K W c d σ X z
  generalize hp : (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) = p at hu ⊢
  generalize hq : (SubspaceGraphChart.coordinates
    (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _)) = a at hu ⊢
  generalize hb : (L.quotientFieldSubspaceGraphBasis D m hm K W) = b at hu ⊢
  generalize hf : (L.quotientFieldFlagOperator D m hm K X p d) = f at hu ⊢
  exact SubspaceGraphChart.scalar_transform_input_permutation b c σ (NaiveOrthogonal.globalRing X) f a hu

/-- Both operators give the same whole output on every pivot overlap. -/
theorem quotientFieldGraphInputPivot_compatible (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d τ)
    (h : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ =
      q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d τ) :
    p ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ =
      q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d τ := by
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ X p
  have hq := L.quotientFieldGraphInputPivotSender_image D m hm K W c d τ X q
  have hfst := congrArg (fun z => z ≫ fst _ _) h
  have hsnd := congrArg (fun z => z ≫ snd _ _) h
  simp only [Category.assoc] at hfst hsnd
  rw [hfst,hsnd] at hp
  simp only [quotientFieldGraphInputPivotToGlued,← Category.assoc]
  change (p ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) =
    (q ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d τ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) τ)
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr (hp.symm.trans hq)

attribute [local instance] quotientFieldGraphInputPivotInclusion_open

/-- Whole regular transform on the E times graph chart. -/
def quotientFieldGraphInputTransform (d : Bool) :
    L.quotientFieldGraphParameterProduct D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  GraphChartMorphismDescent.glue
    (L.quotientFieldGraphInputPivotObject D m hm K W c d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W c d)
    (L.quotientFieldGraphInputPivotToGlued D m hm K W c d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W c d)
    (L.quotientFieldGraphInputPivot_compatible D m hm K W c d)

/-- Every regular pivot sender is the exact restriction of the whole morphism. -/
theorem quotientFieldGraphInputTransform_restrict (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫
      L.quotientFieldGraphInputTransform D m hm K W c d =
      L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ :=
  GraphChartMorphismDescent.inclusion_glue _ _ _ _ _ σ

/-- Uniqueness for whole regular maps with the same local restrictions. -/
theorem quotientFieldGraphInputTransform_unique (d : Bool)
    (g : L.quotientFieldGraphParameterProduct D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K))
    (hg : ∀ σ : L.quotientFieldGraphCoordinatePerm D m hm K W,
      L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ g =
        L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ) :
    g = L.quotientFieldGraphInputTransform D m hm K W c d :=
  GraphChartMorphismDescent.glue_unique _ _ _ _ _ g hg

/-- Every Scheme test factors through its whole pivot open with exactly the old local value. -/
theorem quotientFieldGraphInputTransform_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (z : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ) :
    (z ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ) ≫
      L.quotientFieldGraphInputTransform D m hm K W c d =
    (z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) ≫
      SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
        (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) := by
  rw [Category.assoc,L.quotientFieldGraphInputTransform_restrict]
  rfl

/-- Pulling back the finite pivot family covers every whole Scheme test. -/
def quotientFieldGraphInputTransformTestCover (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W) : X.left.OpenCover :=
  GraphChartMorphismDescent.testCover
    (L.quotientFieldGraphInputPivotObject D m hm K W c d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W c d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W c d) X x

abbrev quotientFieldGraphInputTransformTestPiece (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  GraphChartMorphismDescent.testPiece
    (L.quotientFieldGraphInputPivotObject D m hm K W c d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W c d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W c d) X x σ

def quotientFieldGraphInputTransformTestInclusion (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputTransformTestPiece D m hm K W c d X x σ ⟶ X :=
  GraphChartMorphismDescent.testInclusion _ _ _ X x σ

def quotientFieldGraphInputTransformTestToPivot (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputTransformTestPiece D m hm K W c d X x σ ⟶
      L.quotientFieldGraphInputPivotObject D m hm K W c d σ :=
  GraphChartMorphismDescent.testToOpen _ _ _ X x σ

/-- Exact parameter triangle on every pullback piece. -/
theorem quotientFieldGraphInputTransformTest_fac (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputTransformTestToPivot D m hm K W c d X x σ ≫
      L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ =
    L.quotientFieldGraphInputTransformTestInclusion D m hm K W c d X x σ ≫ x :=
  GraphChartMorphismDescent.testToOpen_fac _ _ _ X x σ

/-- Local value of the whole regular map on the cover of ANY Scheme test. -/
theorem quotientFieldGraphInputTransformTest_value (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphInputTransformTestInclusion D m hm K W c d X x σ ≫ x ≫
      L.quotientFieldGraphInputTransform D m hm K W c d =
    L.quotientFieldGraphInputTransformTestToPivot D m hm K W c d X x σ ≫
      L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ :=
  GraphChartMorphismDescent.glue_testCover _ _ _ _ _ X x σ

/-- Both old operators transport the entire scalar graph on each test-cover piece. -/
theorem quotientFieldGraphInputTransformTest_image (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    let Y := L.quotientFieldGraphInputTransformTestPiece D m hm K W c d X x σ
    let e := L.quotientFieldGraphInputTransformTestInclusion D m hm K W c d X x σ
    let z := L.quotientFieldGraphInputTransformTestToPivot D m hm K W c d X x σ
    (SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing Y)
      (SubspaceGraphChart.coordinates (e ≫ x ≫ snd _ _))).map
      (L.quotientFieldFlagOperator D m hm K Y (e ≫ x ≫ fst _ _) d) =
    SubspaceGraphChart.scalarGraph (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) (NaiveOrthogonal.globalRing Y)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ)) := by
  dsimp only
  have hi := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ
    (L.quotientFieldGraphInputTransformTestPiece D m hm K W c d X x σ)
    (L.quotientFieldGraphInputTransformTestToPivot D m hm K W c d X x σ)
  have hf := L.quotientFieldGraphInputTransformTest_fac D m hm K W c d X x σ
  rw [← Category.assoc _ _ (snd _ _),← Category.assoc _ _ (fst _ _),hf] at hi
  simpa only [Category.assoc] using hi

/-- Different INPUT charts with the same entire glued family have the same regular output. -/
theorem quotientFieldGraphInputPivot_basis_compatible
    (e : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W e d τ)
    (hg : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _ =
      q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W e d τ ≫ fst _ _)
    (hin : (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) ≫
        SubspaceGraphChart.basisGluedChartOver c =
      (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W e d τ ≫ snd _ _) ≫
        SubspaceGraphChart.basisGluedChartOver e) :
    p ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ =
      q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W e d τ := by
  have hs := (SubspaceGraphChart.basisGluedChart_eq_iff X c e _ _).mp hin
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ X p
  have hq := L.quotientFieldGraphInputPivotSender_image D m hm K W e d τ X q
  rw [hg,hs] at hp
  simp only [quotientFieldGraphInputPivotToGlued,← Category.assoc]
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr (hp.symm.trans hq)

/-- Whole regular input-basis compatibility, established on TWO pulled-back covers. -/
theorem quotientFieldGraphInputTransform_basis_compatible
    (e : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (hg : p ≫ fst _ _ = q ≫ fst _ _)
    (hin : (p ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver c =
      (q ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver e) :
    p ≫ L.quotientFieldGraphInputTransform D m hm K W c d =
      q ≫ L.quotientFieldGraphInputTransform D m hm K W e d := by
  refine GraphChartMorphismDescent.maps_eq_of_covers
    (L.quotientFieldGraphInputPivotObject D m hm K W c d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W c d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W c d)
    (L.quotientFieldGraphInputPivotObject D m hm K W e d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W e d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W e d)
    (L.quotientFieldGraphInputTransform D m hm K W c d)
    (L.quotientFieldGraphInputTransform D m hm K W e d)
    (lift (fst _ _) (snd _ _ ≫ SubspaceGraphChart.basisGluedChartOver c))
    (lift (fst _ _) (snd _ _ ≫ SubspaceGraphChart.basisGluedChartOver e)) ?_ X p q ?_
  · intro T σ τ z w he
    have hg' := congrArg (fun f => f ≫ fst _ _) he
    have hin' := congrArg (fun f => f ≫ snd _ _) he
    simp only [Category.assoc,lift_fst] at hg'
    simp only [Category.assoc,lift_snd] at hin'
    have hz := L.quotientFieldGraphInputPivot_basis_compatible D m hm K W c e d T σ τ
      z w hg' (by simpa only [Category.assoc] using hin')
    have hzc := L.quotientFieldGraphInputTransform_tests D m hm K W c d T σ z
    have hwe := L.quotientFieldGraphInputTransform_tests D m hm K W e d T τ w
    simpa only [quotientFieldGraphInputPivotToGlued,Category.assoc] using
      hzc.trans (hz.trans hwe.symm)
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc,lift_fst] using hg
    · simpa only [Category.assoc,lift_snd] using hin

attribute [local instance] quotientFieldGraphPermutedPivotInclusion_open

/-- The all-basis construction restricts to the same old whole OWN-chart morphism. -/
theorem quotientFieldGraphInputTransform_own (d : Bool) :
    L.quotientFieldGraphInputTransform D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) d =
    L.quotientFieldGraphChartTransform D m hm K W d := by
  let b := L.quotientFieldSubspaceGraphBasis D m hm K W
  let P := L.quotientFieldGraphParameterProduct D m hm K W
  refine GraphChartMorphismDescent.maps_eq_of_covers
    (L.quotientFieldGraphInputPivotObject D m hm K W b d)
    (L.quotientFieldGraphInputPivotInclusion D m hm K W b d)
    (L.quotientFieldGraphInputPivot_cover D m hm K W b d)
    (L.quotientFieldGraphPermutedPivotObject D m hm K W d)
    (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d)
    (L.quotientFieldGraphPermutedPivot_cover D m hm K W d)
    (L.quotientFieldGraphInputTransform D m hm K W b d)
    (L.quotientFieldGraphChartTransform D m hm K W d)
    (𝟙 P) (𝟙 P) ?_ P (𝟙 P) (𝟙 P) (by simp)
  intro T σ τ p q h
  have ht : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ =
      q ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d τ := by
    dsimp only [P] at h
    simpa only [Category.comp_id] using h
  have hg := congrArg (fun f => f ≫ fst _ _) ht
  have hin := congrArg (fun f => f ≫ snd _ _) ht
  simp only [Category.assoc] at hg hin
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W b d σ T p
  have hq := L.quotientFieldGraphPermutedPivotSender_image D m hm K W d τ T q
  dsimp only [quotientFieldSubspaceGraph] at hq
  rw [hg,hin] at hp
  have ho := (SubspaceGraphChart.basisGluedChart_eq_iff T _ _ _ _).mpr (hp.symm.trans hq)
  have hpn := L.quotientFieldGraphInputTransform_tests D m hm K W b d T σ p
  have hqo := L.quotientFieldGraphChartTransform_tests D m hm K W d T τ q
  simpa only [Category.assoc] using hpn.trans (ho.trans hqo.symm)

end LocalDensityMass.BasedLattice
