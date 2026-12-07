import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphGlobalTransform

/-! Whole inverse laws for same regular transforms on same graph scheme.
Multiplication action laws and flag geometry remain separate obligations. -/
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

/-- Both old operators are inverses over entire Gamma(X). -/
theorem quotientFieldFlagOperator_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    (L.quotientFieldFlagOperator D m hm K X g (!d)).comp
      (L.quotientFieldFlagOperator D m hm K X g d) = LinearMap.id := by
  let pt := NaiveOrthogonal.schemePointsMulEquiv 0 X
    (g ≫ (L.quotientFieldBorelLineRepresentation D m hm K).morphism)
  cases d
  · change (Matrix.toLin _ _ pt.inverse).comp (Matrix.toLin _ _ pt.matrix) = _
    rw [← Matrix.toLin_mul,pt.inverse_mul]; simp
  · change (Matrix.toLin _ _ pt.matrix).comp (Matrix.toLin _ _ pt.inverse) = _
    rw [← Matrix.toLin_mul,pt.mul_inverse]; simp

/-- On TWO whole pivot domains, the opposite sender recovers the glued family. -/
theorem quotientFieldGraphInputPivot_inverse
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ) (!d) τ)
    (hg : q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) (!d) τ ≫ fst _ _ =
      p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _)
    (ha : q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) (!d) τ ≫ snd _ _ =
      p ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) :
    q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) (!d) τ =
      (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) ≫
        SubspaceGraphChart.basisGluedChartOver c := by
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ X p
  have hq := L.quotientFieldGraphInputPivotSender_image D m hm K W
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ) (!d) τ X q
  rw [hg,ha] at hq
  change (SubspaceGraphChart.scalarGraph _ _ _).map _ = _ at hp
  rw [← hp,← Submodule.map_comp,L.quotientFieldFlagOperator_inverse,Submodule.map_id] at hq
  simp only [quotientFieldGraphInputPivotToGlued,← Category.assoc]
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr hq.symm

/-- Same group parameter, same whole global graph transform. -/
def quotientFieldGraphPairTransform (d : Bool) :
    L.quotientFieldGraphGlobalParameter D m hm K W ⟶
      L.quotientFieldGraphGlobalParameter D m hm K W :=
  lift (fst _ _) (L.quotientFieldGraphGlobalTransform D m hm K W d)

theorem quotientFieldGraphPairTransform_fst (d : Bool) :
    L.quotientFieldGraphPairTransform D m hm K W d ≫ fst _ _ = fst _ _ := by
  exact lift_fst _ _

theorem quotientFieldGraphPairTransform_snd (d : Bool) :
    L.quotientFieldGraphPairTransform D m hm K W d ≫ snd _ _ =
      L.quotientFieldGraphGlobalTransform D m hm K W d := by
  exact lift_snd _ _

theorem quotientFieldGraphPairTransform_chart
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool) :
    L.quotientFieldGraphGlobalChartInput D m hm K W c ≫
      L.quotientFieldGraphPairTransform D m hm K W d =
    lift (fst _ _) (L.quotientFieldGraphInputTransform D m hm K W c d) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,quotientFieldGraphPairTransform_fst,
      quotientFieldGraphGlobalChartInput,lift_fst]
  · simp only [Category.assoc,quotientFieldGraphPairTransform_snd,lift_snd]
    exact L.quotientFieldGraphGlobalTransform_chart D m hm K W c d


attribute [local instance] quotientFieldGraphInputPivotInclusion_open

/-- The opposite whole regular transform recovers every input chart.
The two successive pullback covers keep arbitrary Scheme tests whole. -/
theorem quotientFieldGraphInputTransform_inverse
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool) :
    lift (fst _ _) (L.quotientFieldGraphInputTransform D m hm K W c d) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W (!d) =
    snd _ _ ≫ SubspaceGraphChart.basisGluedChartOver c := by
  let U := L.quotientFieldGraphInputPivotObject D m hm K W c d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W c d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W c d
  apply GraphChartMorphismDescent.hom_ext U j cover
  intro σ
  let Y := U σ
  let b := L.quotientFieldGraphCoordinateBasis D m hm K W σ
  let r := L.quotientFieldGraphInputPivotSender D m hm K W c d σ
  let t : Y ⟶ L.quotientFieldGraphParameterProduct D m hm K W :=
    lift (j σ ≫ fst _ _) r
  have hf : j σ ≫ lift (fst _ _) (L.quotientFieldGraphInputTransform D m hm K W c d) =
      t ≫ L.quotientFieldGraphGlobalChartInput D m hm K W b := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t,quotientFieldGraphGlobalChartInput,Category.assoc,lift_fst]
    · simp only [quotientFieldGraphGlobalChartInput,Category.assoc,lift_snd]
      rw [← Category.assoc,show t ≫ snd _ _ = r from lift_snd _ _]
      exact L.quotientFieldGraphInputTransform_restrict D m hm K W c d σ
  rw [← Category.assoc,hf,Category.assoc,L.quotientFieldGraphGlobalTransform_chart]
  let V := L.quotientFieldGraphInputPivotObject D m hm K W b (!d)
  let k := L.quotientFieldGraphInputPivotInclusion D m hm K W b (!d)
  let cover' := L.quotientFieldGraphInputPivot_cover D m hm K W b (!d)
  apply GraphChartMorphismDescent.test_hom_ext V k cover' Y t
  intro τ
  let Z := GraphChartMorphismDescent.testPiece V k cover' Y t τ
  let e := GraphChartMorphismDescent.testInclusion V k cover' Y t τ
  let q := GraphChartMorphismDescent.testToOpen V k cover' Y t τ
  have ht : q ≫ k τ = e ≫ t := GraphChartMorphismDescent.testToOpen_fac V k cover' Y t τ
  have hg : q ≫ k τ ≫ fst _ _ = e ≫ j σ ≫ fst _ _ := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_fst]
  have ha : q ≫ k τ ≫ snd _ _ = e ≫ r := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_snd]
  have hi := L.quotientFieldGraphInputPivot_inverse D m hm K W c d Z σ τ e q
    (by simpa only [Category.assoc] using hg)
    (by simpa only [Category.assoc] using ha)
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W b (!d) Z τ q
  rw [ht] at hv
  simpa only [Category.assoc] using hv.trans hi

attribute [local instance] quotientFieldGraphGlobalPieceInclusion_open

/-- Both regular global operators compose to the old graph projection, on the entire product. -/
theorem quotientFieldGraphGlobalTransform_inverse (d : Bool) :
    L.quotientFieldGraphPairTransform D m hm K W d ≫
      L.quotientFieldGraphGlobalTransform D m hm K W (!d) = snd _ _ := by
  apply GraphChartMorphismDescent.hom_ext
    (L.quotientFieldGraphGlobalPiece D m hm K W)
    (L.quotientFieldGraphGlobalPieceInclusion D m hm K W)
    (L.quotientFieldGraphGlobalPiece_cover D m hm K W)
  intro σ
  let b := L.quotientFieldGraphCoordinateBasis D m hm K W σ
  let p := L.quotientFieldGraphGlobalPieceParameters D m hm K W σ
  let j := L.quotientFieldGraphGlobalPieceInclusion D m hm K W σ
  have hf : j ≫ L.quotientFieldGraphPairTransform D m hm K W d =
      p ≫ lift (fst _ _) (L.quotientFieldGraphInputTransform D m hm K W b d) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,quotientFieldGraphPairTransform_fst,lift_fst,p,
        quotientFieldGraphGlobalPieceParameters]
      rfl
    · simp only [Category.assoc,quotientFieldGraphPairTransform_snd,lift_snd]
      exact L.quotientFieldGraphGlobalTransform_restrict D m hm K W d σ
  rw [← Category.assoc,hf,Category.assoc,L.quotientFieldGraphInputTransform_inverse]
  change (p ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver b = j ≫ snd _ _
  simpa only [p,quotientFieldGraphGlobalPieceParameters,lift_snd] using
    L.quotientFieldGraphGlobalPiece_fac D m hm K W σ

/-- Both opposite regular arrows are whole inverses while the same group parameter is fixed. -/
theorem quotientFieldGraphPairTransform_inverse (d : Bool) :
    L.quotientFieldGraphPairTransform D m hm K W d ≫
      L.quotientFieldGraphPairTransform D m hm K W (!d) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,quotientFieldGraphPairTransform_fst,Category.id_comp]
  · simp only [Category.assoc,quotientFieldGraphPairTransform_snd,Category.id_comp]
    exact L.quotientFieldGraphGlobalTransform_inverse D m hm K W d


/-- The same forward and backward regular arrows are a whole-product Iso. -/
def quotientFieldGraphGlobalIso :
    L.quotientFieldGraphGlobalParameter D m hm K W ≅
      L.quotientFieldGraphGlobalParameter D m hm K W where
  hom := L.quotientFieldGraphPairTransform D m hm K W false
  inv := L.quotientFieldGraphPairTransform D m hm K W true
  hom_inv_id := L.quotientFieldGraphPairTransform_inverse D m hm K W false
  inv_hom_id := L.quotientFieldGraphPairTransform_inverse D m hm K W true

/-- The whole Iso is also over the same group inside Over Spec K. -/
def quotientFieldGraphGlobalIsoOverGroup :
    Over.mk (fst _ _ : L.quotientFieldGraphGlobalParameter D m hm K W ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) ≅
    Over.mk (fst _ _ : L.quotientFieldGraphGlobalParameter D m hm K W ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) :=
  Over.isoMk (L.quotientFieldGraphGlobalIso D m hm K W)
    (L.quotientFieldGraphPairTransform_fst D m hm K W false)

/-- Every Scheme test of the whole arrows retains both parameters and recovers its graph. -/
theorem quotientFieldGraphGlobalTransform_inverse_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphGlobalParameter D m hm K W) :
    lift (x ≫ fst _ _) (x ≫ L.quotientFieldGraphGlobalTransform D m hm K W d) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W (!d) = x ≫ snd _ _ := by
  have hx : lift (x ≫ fst _ _) (x ≫ L.quotientFieldGraphGlobalTransform D m hm K W d) =
      x ≫ L.quotientFieldGraphPairTransform D m hm K W d := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst,Category.assoc,quotientFieldGraphPairTransform_fst]
    · simp only [lift_snd,Category.assoc,quotientFieldGraphPairTransform_snd]
  rw [hx,Category.assoc,L.quotientFieldGraphGlobalTransform_inverse]

/-- The identity of the same group acts by the identity OLD operator. -/
theorem quotientFieldFlagOperator_one
    (X : Over (NaiveOrthogonal.Base (A := K))) (d : Bool) :
    L.quotientFieldFlagOperator D m hm K X 1 d = LinearMap.id := by
  letI : GrpObj (Unitriangular.glObject K
      (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) := NaiveOrthogonal.groupObject 0
  have hp : NaiveOrthogonal.schemePointsMulEquiv 0 X
      ((1 : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) ≫
        (L.quotientFieldBorelLineRepresentation D m hm K).morphism) = 1 := by
    rw [MonObj.one_comp,map_one]
  cases d <;> simp only [quotientFieldFlagOperator,hp,Bool.false_eq_true,if_false,if_true]
  · change Matrix.toLin _ _ (1 : Matrix _ _ _) = _
    simp
  · change Matrix.toLin _ _ (1 : Matrix _ _ _) = _
    simp

/-- Each pivot sender over the identity gives the same glued input family. -/
theorem quotientFieldGraphInputPivot_one
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (hg : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _ = 1) :
    p ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ =
      (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) ≫
        SubspaceGraphChart.basisGluedChartOver c := by
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ X p
  rw [hg,L.quotientFieldFlagOperator_one,Submodule.map_id] at hp
  simp only [quotientFieldGraphInputPivotToGlued,← Category.assoc]
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr hp.symm

/-- Every whole input-chart test over the identity recovers its family. -/
theorem quotientFieldGraphInputTransform_one
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (hg : x ≫ fst _ _ = 1) :
    x ≫ L.quotientFieldGraphInputTransform D m hm K W c d =
      (x ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver c := by
  let U := L.quotientFieldGraphInputPivotObject D m hm K W c d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W c d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W c d
  apply GraphChartMorphismDescent.test_hom_ext U j cover X x
  intro σ
  let Y := GraphChartMorphismDescent.testPiece U j cover X x σ
  let e := GraphChartMorphismDescent.testInclusion U j cover X x σ
  let p := GraphChartMorphismDescent.testToOpen U j cover X x σ
  have ht : p ≫ j σ = e ≫ x := GraphChartMorphismDescent.testToOpen_fac U j cover X x σ
  have hg' : p ≫ j σ ≫ fst _ _ = 1 := by
    rw [← Category.assoc,ht,Category.assoc,hg,MonObj.comp_one]
  have hi := L.quotientFieldGraphInputPivot_one D m hm K W c d Y σ p hg'
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W c d Y σ p
  rw [ht] at hv
  rw [← Category.assoc _ (j σ) (snd _ _),ht] at hi
  simpa only [Category.assoc] using hv.trans hi

/-- Whole unit law for both old regular maps on the same glued graph object. -/
theorem quotientFieldGraphGlobalTransform_one (d : Bool) :
    lift 1 (𝟙 (SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K))) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d = 𝟙 _ := by
  let Z := SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
    (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (V := L.quotientFieldBorelLineIndex D m hm K → K)
  apply GraphChartMorphismDescent.hom_ext
    (fun _ : L.quotientFieldGraphCoordinatePerm D m hm K W =>
      L.quotientFieldSubspaceGraphChart D m hm K W)
    (fun σ => SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ))
    (SubspaceGraphChart.permutationGluedChart_cover (L.quotientFieldSubspaceGraphBasis D m hm K W))
  intro σ
  let b := L.quotientFieldGraphCoordinateBasis D m hm K W σ
  let C := L.quotientFieldSubspaceGraphChart D m hm K W
  let x : C ⟶ L.quotientFieldGraphParameterProduct D m hm K W := lift 1 (𝟙 C)
  have ht : SubspaceGraphChart.basisGluedChartOver b ≫ lift 1 (𝟙 Z) =
      x ≫ L.quotientFieldGraphGlobalChartInput D m hm K W b := by
    have hxf : x ≫ fst _ _ = 1 := lift_fst _ _
    have hxs : x ≫ snd _ _ = 𝟙 C := lift_snd _ _
    have hcf : L.quotientFieldGraphGlobalChartInput D m hm K W b ≫ fst _ _ = fst _ _ :=
      lift_fst _ _
    have hcs : L.quotientFieldGraphGlobalChartInput D m hm K W b ≫ snd _ _ =
        snd _ _ ≫ SubspaceGraphChart.basisGluedChartOver b := lift_snd _ _
    dsimp only [Z]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,lift_fst,hcf,hxf,MonObj.comp_one]
    · rw [Category.assoc,lift_snd,Category.comp_id,Category.assoc,hcs,← Category.assoc,hxs,
        Category.id_comp]
  rw [← Category.assoc,ht,Category.assoc,L.quotientFieldGraphGlobalTransform_chart]
  have hi := L.quotientFieldGraphInputTransform_one D m hm K W b d C x (lift_fst _ _)
  simpa only [x,lift_snd,Category.id_comp,Category.comp_id] using hi

end LocalDensityMass.BasedLattice
