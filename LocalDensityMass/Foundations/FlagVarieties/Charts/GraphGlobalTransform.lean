import LocalDensityMass.Lattice.QuotientBorelGraphInputBasis

/-! Whole regular transforms on same group times same glued graph scheme.
Group action laws and flag geometry are separate obligations. -/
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

attribute [local instance] SubspaceGraphChart.basisGluedChartOver_open

abbrev quotientFieldGraphCoordinateBasis
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  SubspaceGraphChart.permutationBasis (L.quotientFieldSubspaceGraphBasis D m hm K W) σ

/-- Same true group times same existing glued graph object. -/
abbrev quotientFieldGraphGlobalParameter :=
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm)) ⊗
    SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)

/-- Whole pullback of each fixed coordinate chart along the second projection. -/
abbrev quotientFieldGraphGlobalPiece
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :=
  GraphChartMorphismDescent.testPiece
    (fun _ : L.quotientFieldGraphCoordinatePerm D m hm K W =>
      L.quotientFieldSubspaceGraphChart D m hm K W)
    (fun τ => SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldGraphCoordinateBasis D m hm K W τ))
    (SubspaceGraphChart.permutationGluedChart_cover (L.quotientFieldSubspaceGraphBasis D m hm K W))
    (L.quotientFieldGraphGlobalParameter D m hm K W) (snd _ _) σ

def quotientFieldGraphGlobalPieceInclusion
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPiece D m hm K W σ ⟶
      L.quotientFieldGraphGlobalParameter D m hm K W :=
  GraphChartMorphismDescent.testInclusion _ _ _ _ (snd _ _) σ

def quotientFieldGraphGlobalPieceChart
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPiece D m hm K W σ ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  GraphChartMorphismDescent.testToOpen _ _ _ _ (snd _ _) σ

theorem quotientFieldGraphGlobalPiece_fac
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPieceChart D m hm K W σ ≫
        SubspaceGraphChart.basisGluedChartOver (L.quotientFieldGraphCoordinateBasis D m hm K W σ) =
      L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ ≫ snd _ _ :=
  GraphChartMorphismDescent.testToOpen_fac _ _ _ _ (snd _ _) σ

theorem quotientFieldGraphGlobalPieceInclusion_open
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    IsOpenImmersion (L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ).left :=
  GraphChartMorphismDescent.testInclusion_open _ _ _ _ (snd _ _) σ

theorem quotientFieldGraphGlobalPiece_cover
    (x : (L.quotientFieldGraphGlobalParameter D m hm K W).left) :
    ∃ (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
      (y : (L.quotientFieldGraphGlobalPiece D m hm K W σ).left),
      (L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ).left y = x :=
  GraphChartMorphismDescent.testInclusion_cover _ _ _ _ (snd _ _) x

/-- Group and whole coordinate family on this whole piece. -/
def quotientFieldGraphGlobalPieceParameters
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPiece D m hm K W σ ⟶
      L.quotientFieldGraphParameterProduct D m hm K W :=
  lift (L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ ≫ fst _ _)
    (L.quotientFieldGraphGlobalPieceChart D m hm K W σ)

def quotientFieldGraphGlobalPieceTransform (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPiece D m hm K W σ ⟶
      SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  L.quotientFieldGraphGlobalPieceParameters D m hm K W σ ≫
    L.quotientFieldGraphInputTransform D m hm K W
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d

/-- Compatibility of whole regular maps on group--glued-chart pieces. -/
theorem quotientFieldGraphGlobalPiece_compatible (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphGlobalPiece D m hm K W σ)
    (q : X ⟶ L.quotientFieldGraphGlobalPiece D m hm K W τ)
    (h : p ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ =
      q ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W τ) :
    p ≫ L.quotientFieldGraphGlobalPieceTransform D m hm K W d σ =
      q ≫ L.quotientFieldGraphGlobalPieceTransform D m hm K W d τ := by
  simp only [quotientFieldGraphGlobalPieceTransform,← Category.assoc]
  apply L.quotientFieldGraphInputTransform_basis_compatible D m hm K W
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ)
    (L.quotientFieldGraphCoordinateBasis D m hm K W τ) d X
  · simp only [quotientFieldGraphGlobalPieceParameters,Category.assoc,lift_fst]
    exact congrArg (fun f => f ≫ fst _ _) h
  · simp only [quotientFieldGraphGlobalPieceParameters,Category.assoc,lift_snd]
    rw [L.quotientFieldGraphGlobalPiece_fac,L.quotientFieldGraphGlobalPiece_fac]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ snd _ _) h

attribute [local instance] quotientFieldGraphGlobalPieceInclusion_open

/-- Both OLD operators yield whole regular maps on the same E times same Z. -/
def quotientFieldGraphGlobalTransform (d : Bool) :
    L.quotientFieldGraphGlobalParameter D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  GraphChartMorphismDescent.glue
    (L.quotientFieldGraphGlobalPiece D m hm K W)
    (L.quotientFieldGraphGlobalPieceInclusion D m hm K W)
    (L.quotientFieldGraphGlobalPieceTransform D m hm K W d)
    (L.quotientFieldGraphGlobalPiece_cover D m hm K W)
    (L.quotientFieldGraphGlobalPiece_compatible D m hm K W d)

theorem quotientFieldGraphGlobalTransform_restrict (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W) :
    L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    L.quotientFieldGraphGlobalPieceTransform D m hm K W d σ :=
  GraphChartMorphismDescent.inclusion_glue _ _ _ _ _ σ

theorem quotientFieldGraphGlobalTransform_unique (d : Bool)
    (g : L.quotientFieldGraphGlobalParameter D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K))
    (hg : ∀ σ : L.quotientFieldGraphCoordinatePerm D m hm K W,
      L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ ≫ g =
        L.quotientFieldGraphGlobalPieceTransform D m hm K W d σ) :
    g = L.quotientFieldGraphGlobalTransform D m hm K W d :=
  GraphChartMorphismDescent.glue_unique _ _ _ _ _ g hg

theorem quotientFieldGraphGlobalTransform_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (z : X ⟶ L.quotientFieldGraphGlobalPiece D m hm K W σ) :
    (z ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    (z ≫ L.quotientFieldGraphGlobalPieceParameters D m hm K W σ) ≫
      L.quotientFieldGraphInputTransform D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d := by
  rw [Category.assoc,L.quotientFieldGraphGlobalTransform_restrict]
  rfl

/-- The group times ANY input chart, inside the same whole global product. -/
def quotientFieldGraphGlobalChartInput
    (c : L.quotientFieldGraphInputBasis D m hm K W) :
    L.quotientFieldGraphParameterProduct D m hm K W ⟶
      L.quotientFieldGraphGlobalParameter D m hm K W :=
  lift (fst _ _) (snd _ _ ≫ SubspaceGraphChart.basisGluedChartOver c)

/-- Exact restriction to every input chart, not just the selected finite atlas. -/
theorem quotientFieldGraphGlobalTransform_chart
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool) :
    L.quotientFieldGraphGlobalChartInput D m hm K W c ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    L.quotientFieldGraphInputTransform D m hm K W c d := by
  let U := L.quotientFieldGraphGlobalPiece D m hm K W
  let j := L.quotientFieldGraphGlobalPieceInclusion D m hm K W
  let cover := L.quotientFieldGraphGlobalPiece_cover D m hm K W
  let P := L.quotientFieldGraphParameterProduct D m hm K W
  let a := L.quotientFieldGraphGlobalChartInput D m hm K W c
  apply GraphChartMorphismDescent.test_hom_ext U j cover P a
  intro σ
  let Y := GraphChartMorphismDescent.testPiece U j cover P a σ
  let e := GraphChartMorphismDescent.testInclusion U j cover P a σ
  let z := GraphChartMorphismDescent.testToOpen U j cover P a σ
  have hz : z ≫ j σ = e ≫ a := GraphChartMorphismDescent.testToOpen_fac U j cover P a σ
  have hz0 : z ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ =
      e ≫ L.quotientFieldGraphGlobalChartInput D m hm K W c := hz
  have hg : (z ≫ L.quotientFieldGraphGlobalPieceParameters D m hm K W σ) ≫ fst _ _ =
      e ≫ fst _ _ := by
    calc
      _ = (z ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ) ≫ fst _ _ := by
        simp only [quotientFieldGraphGlobalPieceParameters,Category.assoc,lift_fst]
      _ = (e ≫ L.quotientFieldGraphGlobalChartInput D m hm K W c) ≫ fst _ _ :=
        congrArg (fun f => f ≫ fst _ _) hz0
      _ = _ := by simp only [quotientFieldGraphGlobalChartInput,Category.assoc,lift_fst]
  have hin : ((z ≫ L.quotientFieldGraphGlobalPieceParameters D m hm K W σ) ≫ snd _ _) ≫
        SubspaceGraphChart.basisGluedChartOver (L.quotientFieldGraphCoordinateBasis D m hm K W σ) =
      (e ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver c := by
    calc
      _ = (z ≫ L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ) ≫ snd _ _ := by
        simp only [quotientFieldGraphGlobalPieceParameters,Category.assoc,lift_snd,
          L.quotientFieldGraphGlobalPiece_fac D m hm K W σ]
      _ = (e ≫ L.quotientFieldGraphGlobalChartInput D m hm K W c) ≫ snd _ _ :=
        congrArg (fun f => f ≫ snd _ _) hz0
      _ = _ := by simp only [quotientFieldGraphGlobalChartInput,Category.assoc,lift_snd]
  have hc := L.quotientFieldGraphInputTransform_basis_compatible D m hm K W
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ) c d Y
    (z ≫ L.quotientFieldGraphGlobalPieceParameters D m hm K W σ) e hg hin
  have hv := L.quotientFieldGraphGlobalTransform_tests D m hm K W d Y σ z
  rw [hz0] at hv
  simpa only [Category.assoc] using hv.trans hc

/-- The whole OWN-chart map is EXACTLY the restriction of the same global map. -/
theorem quotientFieldGraphGlobalTransform_own (d : Bool) :
    L.quotientFieldGraphGlobalChartInput D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    L.quotientFieldGraphChartTransform D m hm K W d :=
  (L.quotientFieldGraphGlobalTransform_chart D m hm K W
    (L.quotientFieldSubspaceGraphBasis D m hm K W) d).trans
      (L.quotientFieldGraphInputTransform_own D m hm K W d)

end LocalDensityMass.BasedLattice
