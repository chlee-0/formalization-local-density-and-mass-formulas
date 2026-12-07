import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphPivotCover
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphTransform
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphAtlasTriple

/-! Finite coordinate-pivot cover of the same group-chart product,
regular receiving graph charts and finite-type/quasicompact graph geometry. -/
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

abbrev quotientFieldGraphCoordinatePerm := Equiv.Perm
  (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (SubspaceGraphChart.complement W)))

/-- Both universal arrays provide the inverse used for the finite cover. -/
theorem quotientFieldGraphUniversalMatrix_inverse (d : Bool) :
    L.quotientFieldGraphUniversalMatrix D m hm K W (!d) *
      L.quotientFieldGraphUniversalMatrix D m hm K W d = 1 :=
  L.quotientFieldGraphMatrix_inverse D m hm K W _ (fst _ _) d

/-- The finite family of determinant localizations of same product. -/
abbrev quotientFieldGraphPermutedPivotObject (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  SubspaceGraphChart.pivotObject (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)

def quotientFieldGraphPermutedPivotInclusion (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphPermutedPivotObject D m hm K W d σ ⟶
      L.quotientFieldGraphParameterProduct D m hm K W :=
  SubspaceGraphChart.pivotInclusion (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) ≫
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv

theorem quotientFieldGraphPermutedPivotInclusion_open (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    IsOpenImmersion (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ).left := by
  letI := SubspaceGraphChart.pivotInclusion_open (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)
  letI : IsOpenImmersion
      (ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)).inv.left := by
    change IsOpenImmersion (L.quotientFieldGraphParameterProduct D m hm K W).left.isoSpec.inv
    infer_instance
  change IsOpenImmersion (_ ≫ _)
  infer_instance

/-- The finite pivot family covers all points of same product. -/
theorem quotientFieldGraphPermutedPivot_cover (d : Bool)
    (x : (L.quotientFieldGraphParameterProduct D m hm K W).left) :
    ∃ (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
      (y : (L.quotientFieldGraphPermutedPivotObject D m hm K W d σ).left),
        (L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ).left y = x := by
  let a := ComponentAffine.globalIso (L.quotientFieldGraphParameterProduct D m hm K W)
  obtain ⟨σ,y,hy⟩ := SubspaceGraphChart.permutedPivotInclusion_cover
    (L.quotientFieldGraphUniversalMatrix D m hm K W d)
    (L.quotientFieldGraphUniversalMatrix D m hm K W (!d))
    (L.quotientFieldGraphUniversalMatrix_inverse D m hm K W d)
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) (a.hom.left x)
  refine ⟨σ,y,?_⟩
  change a.inv.left ((SubspaceGraphChart.pivotInclusion (k := K)
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W)).left y) = x
  rw [hy]
  exact congrArg (fun f => f.left x) a.hom_inv_id

/-- Genuine regular graph sender to the coordinate-permuted receiving chart. -/
def quotientFieldGraphPermutedPivotSender (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphPermutedPivotObject D m hm K W d σ ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.pivotMorphism _ _

/-- Whole regular local map into the same existing glued graph object. -/
def quotientFieldGraphPermutedPivotToGlued (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphPermutedPivotObject D m hm K W d σ ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  L.quotientFieldGraphPermutedPivotSender D m hm K W d σ ≫
    SubspaceGraphChart.basisGluedChartOver (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ)

/-- The finite coordinate chart cover of same glued scheme. -/
theorem quotientFieldGraphGlued_finite_cover
    (x : L.quotientFieldGraphGlued D m hm K W) :
    ∃ (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
      (y : (L.quotientFieldSubspaceGraphChart D m hm K W).left),
        SubspaceGraphChart.basisGluedChart (SubspaceGraphChart.permutationBasis
          (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) y = x :=
  SubspaceGraphChart.permutationGluedChart_cover _ x

theorem quotientFieldGraphGlued_locallyFiniteType :
    LocallyOfFiniteType (L.quotientFieldGraphGluedBase D m hm K W) :=
  SubspaceGraphChart.basisGluedBase_locallyFiniteType (L.quotientFieldSubspaceGraphBasis D m hm K W)

theorem quotientFieldGraphGlued_compact :
    CompactSpace (L.quotientFieldGraphGlued D m hm K W) :=
  SubspaceGraphChart.basisGlued_compact (L.quotientFieldSubspaceGraphBasis D m hm K W)

theorem quotientFieldGraphGlued_quasiCompact :
    QuasiCompact (L.quotientFieldGraphGluedBase D m hm K W) :=
  SubspaceGraphChart.basisGluedBase_quasiCompact (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- The universal coefficients evaluate to both OLD parameters on every Scheme. -/
theorem quotientFieldGraphPermutedPivot_parameters (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ) :
    let f := NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
      (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
      (L.quotientFieldGraphUniversalCoordinates D m hm K W))
    (L.quotientFieldGraphUniversalMatrix D m hm K W d).map f =
      L.quotientFieldGraphMatrix D m hm K W X
        (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d ∧
    (L.quotientFieldGraphUniversalCoordinates D m hm K W).map f =
      SubspaceGraphChart.coordinates
        (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ snd _ _) := by
  let t := z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ
  have htri : t ≫ (ComponentAffine.globalIso
      (L.quotientFieldGraphParameterProduct D m hm K W)).hom =
      z ≫ SubspaceGraphChart.pivotInclusion (k := K)
        (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
        (L.quotientFieldGraphUniversalCoordinates D m hm K W) := by
    simp only [t,quotientFieldGraphPermutedPivotInclusion,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
  have hf := RepresentationProjectiveCharts.globalIso_coordinates
    (L.quotientFieldGraphParameterProduct D m hm K W) t
  rw [htri] at hf
  dsimp only
  rw [hf]
  constructor
  · dsimp only [quotientFieldGraphUniversalMatrix]
    rw [← L.quotientFieldGraphMatrix_precompose D m hm K W t (fst _ _) d]
    rfl
  · dsimp only [quotientFieldGraphUniversalCoordinates]
    rw [← SubspaceGraphChart.coordinates_precompose t (snd _ _)]
    rfl

/-- Every finite pivot-open test has the moving determinant unit. -/
theorem quotientFieldGraphPermutedPivot_test_unit (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ) :
    IsUnit (SubspaceGraphChart.pivot (SubspaceGraphChart.permutedMatrix σ
      (L.quotientFieldGraphMatrix D m hm K W X
        (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d))
      (SubspaceGraphChart.coordinates
        (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ snd _ _))).det := by
  have hu := SubspaceGraphChart.pivot_test_unit
    (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
    (L.quotientFieldGraphUniversalCoordinates D m hm K W) X z
  rw [SubspaceGraphChart.permutedMatrix_map,
    (L.quotientFieldGraphPermutedPivot_parameters D m hm K W d σ X z).1,
    (L.quotientFieldGraphPermutedPivot_parameters D m hm K W d σ X z).2] at hu
  exact hu

/-- Exact regular receiving coordinates for both old operators on every Scheme. -/
theorem quotientFieldGraphPermutedPivotSender_coordinates (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ) :
    SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ) =
      SubspaceGraphChart.transform (SubspaceGraphChart.permutedMatrix σ
        (L.quotientFieldGraphMatrix D m hm K W X
          (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d))
        (SubspaceGraphChart.coordinates
          (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ snd _ _)) := by
  have h : SubspaceGraphChart.coordinates
      (z ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ) =
      SubspaceGraphChart.transform
        ((SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d)).map
          (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
            (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
            (L.quotientFieldGraphUniversalCoordinates D m hm K W))))
        ((L.quotientFieldGraphUniversalCoordinates D m hm K W).map
          (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ SubspaceGraphChart.pivotInclusion (k := K)
            (SubspaceGraphChart.permutedMatrix σ (L.quotientFieldGraphUniversalMatrix D m hm K W d))
            (L.quotientFieldGraphUniversalCoordinates D m hm K W)))) := by
    rw [SubspaceGraphChart.pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
      SmoothSchemeCenterFactorization.coordinates_postcompose]
    exact SubspaceGraphChart.pivotMorphism_coordinates _ _ X z
  rw [SubspaceGraphChart.permutedMatrix_map,
    (L.quotientFieldGraphPermutedPivot_parameters D m hm K W d σ X z).1,
    (L.quotientFieldGraphPermutedPivot_parameters D m hm K W d σ X z).2] at h
  exact h

/-- The whole scalar graph has its entire image in the receiving basis. -/
theorem quotientFieldGraphPermutedPivotSender_image (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphPermutedPivotObject D m hm K W d σ) :
    (L.quotientFieldSubspaceGraph D m hm K W X
      (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ snd _ _)).map
        (L.quotientFieldFlagOperator D m hm K X
          (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d) =
    SubspaceGraphChart.scalarGraph (SubspaceGraphChart.permutationBasis
      (L.quotientFieldSubspaceGraphBasis D m hm K W) σ) (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphPermutedPivotSender D m hm K W d σ)) := by
  rw [L.quotientFieldGraphPermutedPivotSender_coordinates D m hm K W d σ X z]
  have hm₀ := SubspaceGraphChart.toMatrix_permutation
    (L.quotientFieldSubspaceGraphBasis D m hm K W) σ (NaiveOrthogonal.globalRing X)
    (L.quotientFieldFlagOperator D m hm K X
      (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d)
  have hu := L.quotientFieldGraphPermutedPivot_test_unit D m hm K W d σ X z
  dsimp only [quotientFieldGraphMatrix] at hu ⊢
  rw [← hm₀] at hu ⊢
  dsimp only [quotientFieldSubspaceGraph]
  exact SubspaceGraphChart.scalar_transform_graph_between
    (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (SubspaceGraphChart.permutationBasis (L.quotientFieldSubspaceGraphBasis D m hm K W) σ)
    (NaiveOrthogonal.globalRing X)
    (L.quotientFieldFlagOperator D m hm K X
      (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ fst _ _) d)
    (SubspaceGraphChart.coordinates
      (z ≫ L.quotientFieldGraphPermutedPivotInclusion D m hm K W d σ ≫ snd _ _)) hu

/-- Finite-type geometry survives every base change. -/
theorem quotientFieldGraphGluedBaseChange_locallyFiniteType {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd
      (L.quotientFieldGraphGluedBase D m hm K W) t) :=
  SubspaceGraphChart.basisGluedBaseChange_locallyFiniteType
    (L.quotientFieldSubspaceGraphBasis D m hm K W) t

theorem quotientFieldGraphGluedBaseChange_quasiCompact {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    QuasiCompact (CategoryTheory.Limits.pullback.snd
      (L.quotientFieldGraphGluedBase D m hm K W) t) :=
  SubspaceGraphChart.basisGluedBaseChange_quasiCompact
    (L.quotientFieldSubspaceGraphBasis D m hm K W) t

end LocalDensityMass.BasedLattice
