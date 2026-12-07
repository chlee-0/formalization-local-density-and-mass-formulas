import LocalDensityMass.Foundations.FlagVarieties.Charts.FlagGraphChart
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphTransform
import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelCharacterDefectDescent

/-! Old operators transform whole graph submodules on the
unit-pivot locus. Their inverse array recovers the chart point. A regular sender on the universal parameter product
is constructed by principal localization, without a flag action claim. -/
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

/-- Same old operator in the internally chosen two-block scalar basis. -/
def quotientFieldGraphMatrix
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :=
  LinearMap.toMatrix ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange
    (NaiveOrthogonal.globalRing X))
    ((L.quotientFieldSubspaceGraphBasis D m hm K W).baseChange
    (NaiveOrthogonal.globalRing X)) (L.quotientFieldFlagOperator D m hm K X p d)

/-- Every scheme pullback retains the same two-block coefficients. -/
theorem quotientFieldGraphMatrix_precompose
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y)
    (p : Y ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    L.quotientFieldGraphMatrix D m hm K W X (f ≫ p) d =
      (L.quotientFieldGraphMatrix D m hm K W Y p d).map (NaiveOrthogonal.globalPullback f) := by
  have hp := RepresentationOrbit.arrays_precompose _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) f p
  cases d with
  | false =>
    exact SubspaceGraphChart.operator_matrix_natural_eq
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalPullback f)
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) Y p).matrix
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) X (f ≫ p)).matrix
      (congrArg NaiveOrthogonal.Point.matrix hp)
  | true =>
    exact SubspaceGraphChart.operator_matrix_natural_eq
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalPullback f)
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) Y p).inverse
      (RepresentationOrbit.arrays _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) X (f ≫ p)).inverse
      (congrArg NaiveOrthogonal.Point.inverse hp)

/-- The two operators supply both inverse-array identities. -/
theorem quotientFieldGraphMatrix_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    L.quotientFieldGraphMatrix D m hm K W X p (!d) *
      L.quotientFieldGraphMatrix D m hm K W X p d = 1 := by
  let pt := NaiveOrthogonal.schemePointsMulEquiv 0 X
    (p ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)
  have hi : (L.quotientFieldFlagOperator D m hm K X p (!d)).comp
      (L.quotientFieldFlagOperator D m hm K X p d) = LinearMap.id := by
    cases d
    · change (Matrix.toLin _ _ pt.inverse).comp (Matrix.toLin _ _ pt.matrix) = _
      rw [← Matrix.toLin_mul,pt.inverse_mul]; simp
    · change (Matrix.toLin _ _ pt.matrix).comp (Matrix.toLin _ _ pt.inverse) = _
      rw [← Matrix.toLin_mul,pt.mul_inverse]; simp
  unfold quotientFieldGraphMatrix
  rw [← LinearMap.toMatrix_comp,hi,LinearMap.toMatrix_id]

def quotientFieldGraphTransformPoint
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool)
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.point X (SubspaceGraphChart.transform
    (L.quotientFieldGraphMatrix D m hm K W X p d) (SubspaceGraphChart.coordinates q))

/-- Every Scheme has exact whole scalar graph image under both operators. -/
theorem quotientFieldGraphTransform_image
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool)
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (h : IsUnit (SubspaceGraphChart.pivot
      (L.quotientFieldGraphMatrix D m hm K W X p d) (SubspaceGraphChart.coordinates q)).det) :
    (L.quotientFieldSubspaceGraph D m hm K W X q).map
      (L.quotientFieldFlagOperator D m hm K X p d) =
      L.quotientFieldSubspaceGraph D m hm K W X
        (L.quotientFieldGraphTransformPoint D m hm K W X p d q) := by
  unfold quotientFieldSubspaceGraph quotientFieldGraphTransformPoint
  rw [SubspaceGraphChart.point_coordinates]
  exact SubspaceGraphChart.scalar_transform_graph
    (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X)
    (L.quotientFieldFlagOperator D m hm K X p d) (SubspaceGraphChart.coordinates q) h

/-- The inverse chart has a unit pivot, derived from the old inverse array. -/
theorem quotientFieldGraphTransform_inverse_pivot
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool)
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (h : IsUnit (SubspaceGraphChart.pivot
      (L.quotientFieldGraphMatrix D m hm K W X p d) (SubspaceGraphChart.coordinates q)).det) :
    IsUnit (SubspaceGraphChart.pivot (L.quotientFieldGraphMatrix D m hm K W X p (!d))
      (SubspaceGraphChart.coordinates (L.quotientFieldGraphTransformPoint D m hm K W X p d q))).det := by
  rw [quotientFieldGraphTransformPoint,SubspaceGraphChart.point_coordinates]
  exact SubspaceGraphChart.inverse_pivot_unit _ _
    (L.quotientFieldGraphMatrix_inverse D m hm K W X p d) _ h

/-- Both inverse chart maps recover the point. -/
theorem quotientFieldGraphTransform_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool)
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (h : IsUnit (SubspaceGraphChart.pivot
      (L.quotientFieldGraphMatrix D m hm K W X p d) (SubspaceGraphChart.coordinates q)).det) :
    L.quotientFieldGraphTransformPoint D m hm K W X p (!d)
      (L.quotientFieldGraphTransformPoint D m hm K W X p d q) = q := by
  apply SubspaceGraphChart.hom_ext
  simp only [quotientFieldGraphTransformPoint,SubspaceGraphChart.point_coordinates]
  exact SubspaceGraphChart.inverse_transform _ _
    (L.quotientFieldGraphMatrix_inverse D m hm K W X p d) _ h

/-- Same group times its graph chart. -/
abbrev quotientFieldGraphParameterProduct :=
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm)) ⊗
    L.quotientFieldSubspaceGraphChart D m hm K W

/-- Old universal operator coefficients, not replacement representation data. -/
def quotientFieldGraphUniversalMatrix (d : Bool) :=
  L.quotientFieldGraphMatrix D m hm K W
    (L.quotientFieldGraphParameterProduct D m hm K W) (fst _ _) d

def quotientFieldGraphUniversalCoordinates :=
  SubspaceGraphChart.coordinates (snd _ _ : L.quotientFieldGraphParameterProduct D m hm K W ⟶
    L.quotientFieldSubspaceGraphChart D m hm K W)

/-- Whole principal localization of the universal pivot. -/
abbrev quotientFieldGraphPivotObject (d : Bool) :=
  SubspaceGraphChart.pivotObject (k := K)
    (L.quotientFieldGraphUniversalMatrix D m hm K W d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)

/-- Regular sender from the universal pivot localization. -/
def quotientFieldGraphPivotMorphism (d : Bool) :
    L.quotientFieldGraphPivotObject D m hm K W d ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.pivotMorphism _ _


local instance graphParameterProductAffine :
    IsAffine (L.quotientFieldGraphParameterProduct D m hm K W).left := by
  letI : IsAffine (L.quotientFieldSubspaceGraphChart D m hm K W).left := by
    change IsAffine (Spec (CommRingCat.of (MvPolynomial
      (Fin (Module.finrank K (SubspaceGraphChart.complement W)) × Fin (Module.finrank K W)) K)))
    infer_instance
  exact AffineKernelCharacterDefectDescent.product_affine _ _

/-- Open inclusion into the same parameter product. -/
def quotientFieldGraphPivotInclusion (d : Bool) :
    L.quotientFieldGraphPivotObject D m hm K W d ⟶
      L.quotientFieldGraphParameterProduct D m hm K W :=
  SubspaceGraphChart.pivotInclusion (k := K)
    (L.quotientFieldGraphUniversalMatrix D m hm K W d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) ≫
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv

theorem quotientFieldGraphPivotInclusion_open (d : Bool) :
    IsOpenImmersion (L.quotientFieldGraphPivotInclusion D m hm K W d).left := by
  letI := SubspaceGraphChart.pivotInclusion_open (k := K)
    (L.quotientFieldGraphUniversalMatrix D m hm K W d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)
  letI : IsOpenImmersion
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv.left := by
    change IsOpenImmersion (L.quotientFieldGraphParameterProduct D m hm K W).left.isoSpec.inv
    infer_instance
  change IsOpenImmersion (_ ≫ _)
  infer_instance

/-- The regular sender's exact coordinates on every scheme test of the universal pivot open.
The all-test realization below identifies these with the old operators. -/
theorem quotientFieldGraphPivotMorphism_coordinates (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPivotObject D m hm K W d) :
    SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphPivotMorphism D m hm K W d) =
      SubspaceGraphChart.transform
        ((L.quotientFieldGraphUniversalMatrix D m hm K W d).map
          (NaiveOrthogonal.affineOverHomEquiv _ X
            (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
              (L.quotientFieldGraphUniversalMatrix D m hm K W d)
              (L.quotientFieldGraphUniversalCoordinates D m hm K W))))
        ((L.quotientFieldGraphUniversalCoordinates D m hm K W).map
          (NaiveOrthogonal.affineOverHomEquiv _ X
            (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
              (L.quotientFieldGraphUniversalMatrix D m hm K W d)
              (L.quotientFieldGraphUniversalCoordinates D m hm K W)))) := by
  rw [SubspaceGraphChart.pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
    SmoothSchemeCenterFactorization.coordinates_postcompose]
  exact SubspaceGraphChart.pivotMorphism_coordinates _ _ X z


/-- The regular sender realizes both operators on every Scheme. -/
theorem quotientFieldGraphPivotMorphism_on_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPivotObject D m hm K W d) :
    z ≫ L.quotientFieldGraphPivotMorphism D m hm K W d =
      L.quotientFieldGraphTransformPoint D m hm K W X
        (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ fst _ _) d
        (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ snd _ _) := by
  let t := z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d
  have htri : t ≫ (ComponentAffine.globalIso
      (L.quotientFieldGraphParameterProduct D m hm K W)).hom =
      z ≫ SubspaceGraphChart.pivotInclusion (k := K)
        (L.quotientFieldGraphUniversalMatrix D m hm K W d)
        (L.quotientFieldGraphUniversalCoordinates D m hm K W) := by
    simp only [t,quotientFieldGraphPivotInclusion,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
  have hf := RepresentationProjectiveCharts.globalIso_coordinates
    (L.quotientFieldGraphParameterProduct D m hm K W) t
  rw [htri] at hf
  apply SubspaceGraphChart.hom_ext
  rw [quotientFieldGraphPivotMorphism_coordinates,quotientFieldGraphTransformPoint,
    SubspaceGraphChart.point_coordinates,hf]
  dsimp only [quotientFieldGraphUniversalMatrix,quotientFieldGraphUniversalCoordinates]
  rw [← L.quotientFieldGraphMatrix_precompose D m hm K W t (fst _ _) d,
    ← SubspaceGraphChart.coordinates_precompose t (snd _ _)]
  simp only [t,Category.assoc]

/-- Every point of the universal pivot open has the same pivot unit. -/
theorem quotientFieldGraphPivot_test_unit (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPivotObject D m hm K W d) :
    IsUnit (SubspaceGraphChart.pivot
      (L.quotientFieldGraphMatrix D m hm K W X
        (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ fst _ _) d)
      (SubspaceGraphChart.coordinates
        (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ snd _ _))).det := by
  let t := z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d
  have htri : t ≫ (ComponentAffine.globalIso
      (L.quotientFieldGraphParameterProduct D m hm K W)).hom =
      z ≫ SubspaceGraphChart.pivotInclusion (k := K)
        (L.quotientFieldGraphUniversalMatrix D m hm K W d)
        (L.quotientFieldGraphUniversalCoordinates D m hm K W) := by
    simp only [t,quotientFieldGraphPivotInclusion,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
  have hf := RepresentationProjectiveCharts.globalIso_coordinates
    (L.quotientFieldGraphParameterProduct D m hm K W) t
  rw [htri] at hf
  have hu := SubspaceGraphChart.pivot_test_unit
    (L.quotientFieldGraphUniversalMatrix D m hm K W d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) X z
  rw [hf] at hu
  dsimp only [quotientFieldGraphUniversalMatrix,quotientFieldGraphUniversalCoordinates] at hu
  rw [← L.quotientFieldGraphMatrix_precompose D m hm K W t (fst _ _) d,
    ← SubspaceGraphChart.coordinates_precompose t (snd _ _)] at hu
  simpa only [t,Category.assoc] using hu

/-- Entire graph image under the regular localized sender on every Scheme. -/
theorem quotientFieldGraphPivotMorphism_image (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPivotObject D m hm K W d) :
    (L.quotientFieldSubspaceGraph D m hm K W X
      (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ snd _ _)).map
        (L.quotientFieldFlagOperator D m hm K X
          (z ≫ L.quotientFieldGraphPivotInclusion D m hm K W d ≫ fst _ _) d) =
      L.quotientFieldSubspaceGraph D m hm K W X
        (z ≫ L.quotientFieldGraphPivotMorphism D m hm K W d) := by
  rw [quotientFieldGraphPivotMorphism_on_tests]
  exact L.quotientFieldGraphTransform_image D m hm K W X _ d _
    (L.quotientFieldGraphPivot_test_unit D m hm K W d X z)

end LocalDensityMass.BasedLattice
