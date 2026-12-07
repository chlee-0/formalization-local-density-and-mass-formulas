import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GraphTransformMultiplication
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphInverse
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeCoherence

/-! Multiplication compatibility of same whole regular graph maps.
The inverse Boolean direction reverses the group product. -/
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

/-- Both old arrays compose in their exact order. The inverse direction reverses it. -/
theorem quotientFieldFlagOperator_ordered_mul
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    L.quotientFieldFlagOperator D m hm K X (if d then h*g else g*h) d =
      (L.quotientFieldFlagOperator D m hm K X g d).comp
        (L.quotientFieldFlagOperator D m hm K X h d) := by
  exact RepresentationOrbit.linearOperator_ordered_mul _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) X g h d

/-- Whole scalar-family composition on THREE pivot domains. -/
theorem quotientFieldGraphInputPivot_mul
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ υ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ)
    (r : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d υ)
    (ha : q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ snd _ _ =
      p ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ)
    (hin : r ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d υ ≫ snd _ _ =
      p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _)
    (hg : r ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d υ ≫ fst _ _ =
      if d then
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) *
        (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) else
        (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) *
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _)) :
    q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ =
      r ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d υ := by
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W c d σ X p
  have hq := L.quotientFieldGraphInputPivotSender_image D m hm K W
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ X q
  have hr := L.quotientFieldGraphInputPivotSender_image D m hm K W c d υ X r
  rw [ha] at hq
  rw [← hp,← Submodule.map_comp,← L.quotientFieldFlagOperator_ordered_mul,← hg] at hq
  rw [hin] at hr
  simp only [quotientFieldGraphInputPivotToGlued,← Category.assoc]
  exact (SubspaceGraphChart.basisGluedChart_eq_iff X _ _ _ _).mpr (hq.symm.trans hr)


attribute [local instance] quotientFieldGraphInputPivotInclusion_open

/-- TWO successive whole pivot senders equal the direct product transform.
The direct product pivot cover is pulled back as a cover, never chosen globally. -/
theorem quotientFieldGraphInputPivot_mul_transform
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ τ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ)
    (ha : q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ snd _ _ =
      p ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ) :
    q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W
        (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ =
      lift (if d then
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) *
        (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) else
        (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) *
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _))
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) ≫
      L.quotientFieldGraphInputTransform D m hm K W c d := by
  let a := p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _
  let b := q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _
  let v := p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _
  let t : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W :=
    lift (if d then a*b else b*a) v
  let U := L.quotientFieldGraphInputPivotObject D m hm K W c d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W c d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W c d
  apply GraphChartMorphismDescent.test_hom_ext U j cover X t
  intro υ
  let Y := GraphChartMorphismDescent.testPiece U j cover X t υ
  let e := GraphChartMorphismDescent.testInclusion U j cover X t υ
  let r := GraphChartMorphismDescent.testToOpen U j cover X t υ
  have ht : r ≫ j υ = e ≫ t := GraphChartMorphismDescent.testToOpen_fac U j cover X t υ
  have ha' : (e ≫ q) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ snd _ _ =
      (e ≫ p) ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ := by
    simpa only [Category.assoc] using congrArg (fun f => e ≫ f) ha
  have hin : r ≫ j υ ≫ snd _ _ =
      (e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _ := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_snd]
    rfl
  have hg : r ≫ j υ ≫ fst _ _ =
      if d then
        ((e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) *
        ((e ≫ q) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) else
        ((e ≫ q) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
          (L.quotientFieldGraphCoordinateBasis D m hm K W σ) d τ ≫ fst _ _) *
        ((e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _) := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_fst]
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,MonObj.comp_mul,a,b,Category.assoc]
  have hi := L.quotientFieldGraphInputPivot_mul D m hm K W c d Y σ τ υ
    (e ≫ p) (e ≫ q) r ha' hin hg
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W c d Y υ r
  rw [ht] at hv
  simpa only [Category.assoc] using hi.trans hv.symm

/-- Every Scheme restriction to an input chart retains the same old global map. -/
theorem quotientFieldGraphGlobalTransform_chart_tests
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (x : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    lift g (x ≫ SubspaceGraphChart.basisGluedChartOver c) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    lift g x ≫ L.quotientFieldGraphInputTransform D m hm K W c d := by
  have ht : lift g (x ≫ SubspaceGraphChart.basisGluedChartOver c) =
      lift g x ≫ L.quotientFieldGraphGlobalChartInput D m hm K W c := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [quotientFieldGraphGlobalChartInput,Category.assoc,lift_fst]
    · simp only [quotientFieldGraphGlobalChartInput,Category.assoc,lift_snd]
      rw [← Category.assoc,lift_snd]
  rw [ht,Category.assoc,L.quotientFieldGraphGlobalTransform_chart]


/-- Exact naturality of the same regular map on every Scheme. -/
theorem quotientFieldGraphGlobalTransform_natural (d : Bool)
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X)
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    f ≫ (lift g z ≫ L.quotientFieldGraphGlobalTransform D m hm K W d) =
      lift (f ≫ g) (f ≫ z) ≫ L.quotientFieldGraphGlobalTransform D m hm K W d := by
  rw [← Category.assoc,comp_lift]

/-- The first whole pivot sender composed with ANY group parameter equals the product map. -/
theorem quotientFieldGraphInputPivot_mul_global
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W c d σ)
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    lift g (p ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    lift (if d then
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _)*g else
        g*(p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _))
      (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) ≫
      L.quotientFieldGraphInputTransform D m hm K W c d := by
  let b := L.quotientFieldGraphCoordinateBasis D m hm K W σ
  let r := p ≫ L.quotientFieldGraphInputPivotSender D m hm K W c d σ
  let h := p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _
  let v := p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _
  change lift g (r ≫ SubspaceGraphChart.basisGluedChartOver b) ≫ _ = _
  rw [L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W b d X g r]
  let t : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W := lift g r
  let U := L.quotientFieldGraphInputPivotObject D m hm K W b d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W b d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W b d
  apply GraphChartMorphismDescent.test_hom_ext U j cover X t
  intro τ
  let Y := GraphChartMorphismDescent.testPiece U j cover X t τ
  let e := GraphChartMorphismDescent.testInclusion U j cover X t τ
  let q := GraphChartMorphismDescent.testToOpen U j cover X t τ
  have ht : q ≫ j τ = e ≫ t := GraphChartMorphismDescent.testToOpen_fac U j cover X t τ
  have ha : q ≫ j τ ≫ snd _ _ = (e ≫ p) ≫
      L.quotientFieldGraphInputPivotSender D m hm K W c d σ := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_snd,r]
  have hg : q ≫ j τ ≫ fst _ _ = e ≫ g := by
    rw [← Category.assoc,ht]
    simp only [t,Category.assoc,lift_fst]
  have hi := L.quotientFieldGraphInputPivot_mul_transform D m hm K W c d Y σ τ
    (e ≫ p) q ha
  rw [hg] at hi
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W b d Y τ q
  rw [ht] at hv
  have he : (if d then
        ((e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _)*(e ≫ g) else
        (e ≫ g)*((e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ fst _ _)) =
      e ≫ (if d then h*g else g*h) := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,MonObj.comp_mul,h,Category.assoc]
  rw [he] at hi
  have hs : ((e ≫ p) ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W c d σ ≫ snd _ _) =
      e ≫ v := by simp only [v,Category.assoc]
  rw [hs] at hi
  simpa only [t,h,v,← Category.assoc,comp_lift] using hv.trans hi

/-- Multiplication compatibility on every whole Scheme input-chart test. -/
theorem quotientFieldGraphInputTransform_mul
    (c : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W)
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    lift g (p ≫ L.quotientFieldGraphInputTransform D m hm K W c d) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    lift (if d then (p ≫ fst _ _)*g else g*(p ≫ fst _ _)) (p ≫ snd _ _) ≫
      L.quotientFieldGraphInputTransform D m hm K W c d := by
  let U := L.quotientFieldGraphInputPivotObject D m hm K W c d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W c d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W c d
  apply GraphChartMorphismDescent.test_hom_ext U j cover X p
  intro σ
  let Y := GraphChartMorphismDescent.testPiece U j cover X p σ
  let e := GraphChartMorphismDescent.testInclusion U j cover X p σ
  let q := GraphChartMorphismDescent.testToOpen U j cover X p σ
  have ht : q ≫ j σ = e ≫ p := GraphChartMorphismDescent.testToOpen_fac U j cover X p σ
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W c d Y σ q
  rw [ht] at hv
  rw [L.quotientFieldGraphGlobalTransform_natural]
  rw [show e ≫ (p ≫ L.quotientFieldGraphInputTransform D m hm K W c d) =
      q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W c d σ from
        by simpa only [quotientFieldGraphInputPivotToGlued,Category.assoc] using hv]
  have hi := L.quotientFieldGraphInputPivot_mul_global D m hm K W c d Y σ q (e ≫ g)
  have hfst : q ≫ j σ ≫ fst _ _ = e ≫ p ≫ fst _ _ := by rw [← Category.assoc,ht,Category.assoc]
  have hsnd : q ≫ j σ ≫ snd _ _ = e ≫ p ≫ snd _ _ := by rw [← Category.assoc,ht,Category.assoc]
  rw [hfst,hsnd] at hi
  have he : (if d then (e ≫ p ≫ fst _ _)*(e ≫ g) else (e ≫ g)*(e ≫ p ≫ fst _ _)) =
      e ≫ (if d then (p ≫ fst _ _)*g else g*(p ≫ fst _ _)) := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,MonObj.comp_mul,Category.assoc]
  rw [he] at hi
  simpa only [← Category.assoc,comp_lift] using hi


/-- Both whole regular maps obey exact multiplication order on every Scheme and every glued graph map. -/
theorem quotientFieldGraphGlobalTransform_ordered_mul
    (d : Bool) (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    lift g (lift h z ≫ L.quotientFieldGraphGlobalTransform D m hm K W d) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
    lift (if d then h*g else g*h) z ≫ L.quotientFieldGraphGlobalTransform D m hm K W d := by
  let U := fun _ : L.quotientFieldGraphCoordinatePerm D m hm K W =>
    L.quotientFieldSubspaceGraphChart D m hm K W
  let j := fun σ : L.quotientFieldGraphCoordinatePerm D m hm K W =>
    SubspaceGraphChart.basisGluedChartOver (L.quotientFieldGraphCoordinateBasis D m hm K W σ)
  let cover := SubspaceGraphChart.permutationGluedChart_cover
    (L.quotientFieldSubspaceGraphBasis D m hm K W)
  apply GraphChartMorphismDescent.test_hom_ext U j cover X z
  intro σ
  let Y := GraphChartMorphismDescent.testPiece U j cover X z σ
  let e := GraphChartMorphismDescent.testInclusion U j cover X z σ
  let q := GraphChartMorphismDescent.testToOpen U j cover X z σ
  let b := L.quotientFieldGraphCoordinateBasis D m hm K W σ
  have hz : q ≫ j σ = e ≫ z := GraphChartMorphismDescent.testToOpen_fac U j cover X z σ
  rw [L.quotientFieldGraphGlobalTransform_natural,
    L.quotientFieldGraphGlobalTransform_natural,
    L.quotientFieldGraphGlobalTransform_natural]
  have hg : e ≫ (if d then h*g else g*h) = if d then (e ≫ h)*(e ≫ g) else (e ≫ g)*(e ≫ h) := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,MonObj.comp_mul]
  rw [hg,← hz]
  rw [L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W b d Y,
    L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W b d Y]
  have hi := L.quotientFieldGraphInputTransform_mul D m hm K W b d Y
    (lift (e ≫ h) q) (e ≫ g)
  simpa only [lift_fst,lift_snd] using hi

/-- The same forward regular map satisfies the left group-action multiplication law. -/
theorem quotientFieldGraphGlobalTransform_mul
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    lift (g*h) z ≫ L.quotientFieldGraphGlobalTransform D m hm K W false =
      lift g (lift h z ≫ L.quotientFieldGraphGlobalTransform D m hm K W false) ≫
        L.quotientFieldGraphGlobalTransform D m hm K W false :=
  (L.quotientFieldGraphGlobalTransform_ordered_mul D m hm K W false X g h z).symm

/-- The same backward operator has the reversed multiplication law on entire Scheme tests. -/
theorem quotientFieldGraphGlobalTransform_reverse_mul
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    lift (h*g) z ≫ L.quotientFieldGraphGlobalTransform D m hm K W true =
      lift g (lift h z ≫ L.quotientFieldGraphGlobalTransform D m hm K W true) ≫
        L.quotientFieldGraphGlobalTransform D m hm K W true :=
  (L.quotientFieldGraphGlobalTransform_ordered_mul D m hm K W true X g h z).symm


/-- The whole unit law applies to every glued-family Scheme map. -/
theorem quotientFieldGraphGlobalTransform_one_tests
    (d : Bool) (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    lift 1 z ≫ L.quotientFieldGraphGlobalTransform D m hm K W d = z := by
  have hi := congrArg (fun f => z ≫ f)
    (L.quotientFieldGraphGlobalTransform_one D m hm K W d)
  simpa only [← Category.assoc,comp_lift,MonObj.comp_one,Category.comp_id] using hi

/-- The same old backward array equals the forward regular action at the inverse group map. -/
theorem quotientFieldGraphGlobalTransform_group_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K)) :
    lift g z ≫ L.quotientFieldGraphGlobalTransform D m hm K W true =
      lift g⁻¹ z ≫ L.quotientFieldGraphGlobalTransform D m hm K W false := by
  have hx : lift g (lift g⁻¹ z ≫ L.quotientFieldGraphGlobalTransform D m hm K W false) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false = z := by
    rw [← L.quotientFieldGraphGlobalTransform_mul,mul_inv_cancel,
      L.quotientFieldGraphGlobalTransform_one_tests]
  have hi := L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K W false X
    (lift g (lift g⁻¹ z ≫ L.quotientFieldGraphGlobalTransform D m hm K W false))
  simp only [lift_fst,lift_snd,Bool.not_false] at hi
  rw [hx] at hi
  exact hi

/-- Unitor diagram for the same whole regular forward action. -/
theorem quotientFieldGraphAction_unitor :
    (η[(Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)] ▷
      SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K)) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false = (λ_ _).hom :=
  RepresentationProjectiveCharts.cartesianAction_unit_diagram _ _ _
    (L.quotientFieldGraphGlobalTransform_one D m hm K W false)

/-- Associator/multiplication diagram on the entire product. -/
theorem quotientFieldGraphAction_associator :
    (μ[(Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)] ▷
      SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K)) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false =
    (α_ _ _ _).hom ≫
      (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.identityRightInvariantObject D m hm)) ◁
        L.quotientFieldGraphGlobalTransform D m hm K W false) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false :=
  RepresentationProjectiveCharts.cartesianAction_associator_diagram _ _ _
    (L.quotientFieldGraphGlobalTransform_mul D m hm K W)

end LocalDensityMass.BasedLattice
