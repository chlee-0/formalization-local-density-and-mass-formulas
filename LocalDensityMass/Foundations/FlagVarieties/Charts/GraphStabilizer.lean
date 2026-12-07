import LocalDensityMass.Foundations.Representations.GraphStabilizerDescent
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphMultiplication

/-! Universal stabilizer of same zero graph under same regular graph action. -/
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
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))


attribute [local instance] graphParameterProductAffine

attribute [local instance] SubspaceGraphChart.basisGluedChartOver_open

/-- The same zero-graph basepoint, on every Scheme. -/
def quotientFieldGraphBasepoint (X : Over (NaiveOrthogonal.Base (A := K))) :
    X ⟶ SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  SubspaceGraphChart.point X 0 ≫ SubspaceGraphChart.basisGluedChartOver
    (L.quotientFieldSubspaceGraphBasis D m hm K W)

theorem quotientFieldGraphBasepoint_natural
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X) :
    f ≫ L.quotientFieldGraphBasepoint D m hm K W X =
      L.quotientFieldGraphBasepoint D m hm K W Y := by
  rw [quotientFieldGraphBasepoint,← Category.assoc,SubspaceGraphChart.point_zero_precompose]
  rfl

/-- The regular zero-graph orbit map for both operators. -/
def quotientFieldGraphOrbitMap (d : Bool) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) ⟶
    SubspaceGraphChart.basisGluedOver (k := K) (I := Fin (Module.finrank K W))
      (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  lift (𝟙 _) (L.quotientFieldGraphBasepoint D m hm K W _) ≫
    L.quotientFieldGraphGlobalTransform D m hm K W d

theorem quotientFieldGraphOrbitMap_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    g ≫ L.quotientFieldGraphOrbitMap D m hm K W d =
      lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
        L.quotientFieldGraphGlobalTransform D m hm K W d := by
  simp only [quotientFieldGraphOrbitMap,← Category.assoc,comp_lift,Category.comp_id,
    L.quotientFieldGraphBasepoint_natural]

/-- Same old whole one-subspace coefficient group preserves the entire zero graph image equally. -/
theorem quotientFieldGraphClosed_image (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K [W]) :
    (SubspaceGraphChart.scalarGraph (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (NaiveOrthogonal.globalRing X) 0).map
      (L.quotientFieldFlagOperator D m hm K X
        (p ≫ L.quotientFieldFlagClosedInclusion D m hm K [W]) d) =
    SubspaceGraphChart.scalarGraph (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (NaiveOrthogonal.globalRing X) 0 := by
  have hU := L.quotientFieldSubspaceGraph_zero D m hm K W X
  dsimp only [quotientFieldSubspaceGraph] at hU
  rw [SubspaceGraphChart.point_coordinates] at hU
  apply SubspaceGraphChart.map_eq_of_inverse_preserves _ _
    (L.quotientFieldFlagOperator D m hm K X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K [W]) (!d))
  · have hi := L.quotientFieldFlagOperator_inverse D m hm K X
      (p ≫ L.quotientFieldFlagClosedInclusion D m hm K [W]) (!d)
    simpa only [Bool.not_not] using hi
  · rw [hU]
    exact L.quotientFieldFlagClosed_preserves D m hm K [W] X p W (by simp) d
  · rw [hU]
    exact L.quotientFieldFlagClosed_preserves D m hm K [W] X p W (by simp) (!d)

attribute [local instance] quotientFieldGraphInputPivotInclusion_open

/-- Every point of the same whole coefficient group fixes the same zero graph. -/
theorem quotientFieldGraphClosed_fixed (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldFlagClosedObject D m hm K [W]) :
    lift (p ≫ L.quotientFieldFlagClosedInclusion D m hm K [W])
      (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
      L.quotientFieldGraphBasepoint D m hm K W X := by
  let b := L.quotientFieldSubspaceGraphBasis D m hm K W
  rw [quotientFieldGraphBasepoint,
    L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W b d X]
  let x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W :=
    lift (p ≫ L.quotientFieldFlagClosedInclusion D m hm K [W]) (SubspaceGraphChart.point X 0)
  let U := L.quotientFieldGraphInputPivotObject D m hm K W b d
  let j := L.quotientFieldGraphInputPivotInclusion D m hm K W b d
  let cover := L.quotientFieldGraphInputPivot_cover D m hm K W b d
  apply GraphChartMorphismDescent.test_hom_ext U j cover X x
  intro σ
  let Y := GraphChartMorphismDescent.testPiece U j cover X x σ
  let e := GraphChartMorphismDescent.testInclusion U j cover X x σ
  let q := GraphChartMorphismDescent.testToOpen U j cover X x σ
  have ht : q ≫ j σ = e ≫ x := GraphChartMorphismDescent.testToOpen_fac U j cover X x σ
  have hg : q ≫ j σ ≫ fst _ _ = (e ≫ p) ≫ L.quotientFieldFlagClosedInclusion D m hm K [W] := by
    rw [← Category.assoc,ht]
    simp only [x,Category.assoc,lift_fst]
  have hz : q ≫ j σ ≫ snd _ _ = SubspaceGraphChart.point Y 0 := by
    rw [← Category.assoc,ht]
    simp only [x,Category.assoc,lift_snd,SubspaceGraphChart.point_zero_precompose]
    rfl
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W b d σ Y q
  rw [hg,hz,SubspaceGraphChart.point_coordinates] at hp
  have hc := L.quotientFieldGraphClosed_image D m hm K W d Y (e ≫ p)
  have hout : q ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W b d σ =
      L.quotientFieldGraphBasepoint D m hm K W Y := by
    simp only [quotientFieldGraphInputPivotToGlued,quotientFieldGraphBasepoint,← Category.assoc]
    apply (SubspaceGraphChart.basisGluedChart_eq_iff Y _ _ _ _).mpr
    rw [SubspaceGraphChart.point_coordinates]
    exact hp.symm.trans hc
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W b d Y σ q
  rw [ht] at hv
  have hout' := hv.trans hout
  change e ≫ (x ≫ L.quotientFieldGraphInputTransform D m hm K W b d) =
    e ≫ L.quotientFieldGraphBasepoint D m hm K W X
  calc
    _ = L.quotientFieldGraphBasepoint D m hm K W Y := by
      simpa only [Category.assoc] using hout'
    _ = _ := (L.quotientFieldGraphBasepoint_natural D m hm K W e).symm


/-- The same whole coefficient group has a unique lift iff both entire Gamma-images are preserved. -/
theorem quotientFieldFlagClosed_gamma_lift_iff
    (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K s,
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
    ∀ W ∈ s, ∀ (d : Bool) (z : NaiveOrthogonal.globalRing X ⊗[K]
      (L.quotientFieldBorelLineIndex D m hm K → K)),
      z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) →
      L.quotientFieldFlagOperator D m hm K X g d z ∈
        LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
          (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) :=
  SchemeLinear.flagGamma_lift_iff _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s X g

/-- A fixed zero graph remains fixed on every whole Scheme pullback test. -/
theorem quotientFieldGraphFixed_precompose (d : Bool)
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X)
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (h : lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
        L.quotientFieldGraphBasepoint D m hm K W X) :
    lift (f ≫ g) (L.quotientFieldGraphBasepoint D m hm K W Y) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
        L.quotientFieldGraphBasepoint D m hm K W Y := by
  have he := congrArg (fun a => f ≫ a) h
  rw [L.quotientFieldGraphGlobalTransform_natural,
    L.quotientFieldGraphBasepoint_natural] at he
  exact he

/-- Fixing the graph under the forward map forces fixing under the same old backward map. -/
theorem quotientFieldGraphFixed_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (h : lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false =
        L.quotientFieldGraphBasepoint D m hm K W X) :
    lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W true =
        L.quotientFieldGraphBasepoint D m hm K W X := by
  have he := L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K W false X
    (lift g (L.quotientFieldGraphBasepoint D m hm K W X))
  simp only [lift_fst,lift_snd,Bool.not_false] at he
  rw [h] at he
  exact he

/-- On a whole pivot piece, fixing the same zero graph gives entire old scalar preservation. -/
theorem quotientFieldGraphInputPivot_fixed_preserves (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) d σ)
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (hg : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) d σ ≫ fst _ _ = g)
    (hz : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) d σ ≫ snd _ _ = SubspaceGraphChart.point X 0)
    (h : lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d =
        L.quotientFieldGraphBasepoint D m hm K W X) :
    ∀ z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
      (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype),
      L.quotientFieldFlagOperator D m hm K X g d z ∈
        LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
          (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype) := by
  let b := L.quotientFieldSubspaceGraphBasis D m hm K W
  have ht : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ =
      lift g (SubspaceGraphChart.point X 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc,lift_fst] using hg
    · simpa only [Category.assoc,lift_snd] using hz
  have hv := L.quotientFieldGraphInputTransform_tests D m hm K W b d X σ p
  rw [ht] at hv
  have hc := L.quotientFieldGraphGlobalTransform_chart_tests D m hm K W b d X g
    (SubspaceGraphChart.point X 0)
  have hout : p ≫ L.quotientFieldGraphInputPivotToGlued D m hm K W b d σ =
      L.quotientFieldGraphBasepoint D m hm K W X :=
    hv.symm.trans (hc.symm.trans h)
  have hfamily := (SubspaceGraphChart.basisGluedChart_eq_iff X
    (L.quotientFieldGraphCoordinateBasis D m hm K W σ) b
    (p ≫ L.quotientFieldGraphInputPivotSender D m hm K W b d σ)
    (SubspaceGraphChart.point X 0)).mp hout
  rw [SubspaceGraphChart.point_coordinates] at hfamily
  have hp := L.quotientFieldGraphInputPivotSender_image D m hm K W b d σ X p
  rw [hg,hz,SubspaceGraphChart.point_coordinates,hfamily] at hp
  have hU := L.quotientFieldSubspaceGraph_zero D m hm K W X
  dsimp only [quotientFieldSubspaceGraph] at hU
  rw [SubspaceGraphChart.point_coordinates] at hU
  rw [hU] at hp
  intro z hz'
  have hm : L.quotientFieldFlagOperator D m hm K X g d z ∈
      (LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
        (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X) W.subtype)).map
        (L.quotientFieldFlagOperator D m hm K X g d) := ⟨z,hz',rfl⟩
  rwa [hp] at hm


/-- Fixing the same zero graph is equivalent to a UNIQUE whole lift to the same old closed group. -/
theorem quotientFieldGraphClosed_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K [W],
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K [W] = g) ↔
    lift g (L.quotientFieldGraphBasepoint D m hm K W X) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W false =
        L.quotientFieldGraphBasepoint D m hm K W X := by
  constructor
  · rintro ⟨q,rfl,_⟩
    exact L.quotientFieldGraphClosed_fixed D m hm K W false X q
  · intro hfix
    have hinv := L.quotientFieldGraphFixed_inverse D m hm K W X g hfix
    let b := L.quotientFieldSubspaceGraphBasis D m hm K W
    let U := fun d : Bool => L.quotientFieldGraphInputPivotObject D m hm K W b d
    let j := fun d : Bool => L.quotientFieldGraphInputPivotInclusion D m hm K W b d
    let cover := fun d : Bool => L.quotientFieldGraphInputPivot_cover D m hm K W b d
    let x : X ⟶ L.quotientFieldGraphParameterProduct D m hm K W :=
      lift g (SubspaceGraphChart.point X 0)
    let inc := L.quotientFieldFlagClosedInclusion D m hm K [W]
    letI : Mono inc := SchemeLinear.flagClosedInclusion_mono _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) [W]
    have H : ∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K [W],
        q ≫ inc = x ≫ fst _ _ := by
      apply GraphChartMorphismDescent.factor_of_two_covers
        (U false) (j false) (cover false) (U true) (j true) (cover true) inc (fst _ _) x
      intro T σ τ p q f hp hq
      let v := f ≫ g
      have hx : f ≫ x = lift v (SubspaceGraphChart.point T 0) := by
        simp only [x,comp_lift,SubspaceGraphChart.point_zero_precompose,v]
      have ht0 : p ≫ j false σ = lift v (SubspaceGraphChart.point T 0) := hp.trans hx
      have ht1 : q ≫ j true τ = lift v (SubspaceGraphChart.point T 0) := hq.trans hx
      have H' (d : Bool) (υ : L.quotientFieldGraphCoordinatePerm D m hm K W)
          (t : T ⟶ U d υ) (ht : t ≫ j d υ = lift v (SubspaceGraphChart.point T 0)) :
          ∀ z ∈ LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
            (NaiveOrthogonal.globalRing T) (NaiveOrthogonal.globalRing T) W.subtype),
            L.quotientFieldFlagOperator D m hm K T v d z ∈
              LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor
                (NaiveOrthogonal.globalRing T) (NaiveOrthogonal.globalRing T) W.subtype) := by
        apply L.quotientFieldGraphInputPivot_fixed_preserves D m hm K W d T υ t v
        · simpa only [Category.assoc,lift_fst] using congrArg (fun a => a ≫ fst _ _) ht
        · simpa only [Category.assoc,lift_snd] using congrArg (fun a => a ≫ snd _ _) ht
        · cases d
          · exact L.quotientFieldGraphFixed_precompose D m hm K W false f g hfix
          · exact L.quotientFieldGraphFixed_precompose D m hm K W true f g hinv
      obtain ⟨s,hs,_⟩ := (L.quotientFieldFlagClosed_gamma_lift_iff D m hm K [W] T v).mpr
        (by
          intro W' hW' d z hz
          have hW : W' = W := List.mem_singleton.mp hW'
          subst W'
          cases d
          · exact H' false σ p ht0 z hz
          · exact H' true τ q ht1 z hz)
      exact ⟨s,by simpa only [x,Category.assoc,lift_fst,v] using hs⟩
    simpa only [x,lift_fst] using H


/-- Unique whole old coefficient-group lifts are exactly the orbit-map fibre condition. -/
theorem quotientFieldGraphOrbitMap_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K [W],
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K [W] = g) ↔
    g ≫ L.quotientFieldGraphOrbitMap D m hm K W false =
      L.quotientFieldGraphBasepoint D m hm K W X := by
  rw [L.quotientFieldGraphOrbitMap_tests]
  exact L.quotientFieldGraphClosed_lift_iff D m hm K W X g

/-- The entire pullback of same old orbit map over same zero-graph basepoint. -/
abbrev quotientFieldGraphStabilizerObject :=
  pullback (L.quotientFieldGraphOrbitMap D m hm K W false)
    (L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))

/-- Exact group/basepoint triangle of the same old whole coefficient group. -/
theorem quotientFieldGraphStabilizer_inclusion :
    L.quotientFieldFlagClosedInclusion D m hm K [W] ≫
      L.quotientFieldGraphOrbitMap D m hm K W false =
    toUnit (L.quotientFieldFlagClosedObject D m hm K [W]) ≫
      L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))) := by
  rw [L.quotientFieldGraphOrbitMap_tests,L.quotientFieldGraphBasepoint_natural]
  exact L.quotientFieldGraphClosed_fixed D m hm K W false _ (𝟙 _)

/-- Whole comparison into the orbit-map fibre. -/
def quotientFieldGraphStabilizerToFibre :
    L.quotientFieldFlagClosedObject D m hm K [W] ⟶
      L.quotientFieldGraphStabilizerObject D m hm K W :=
  pullback.lift (L.quotientFieldFlagClosedInclusion D m hm K [W]) (toUnit _)
    (L.quotientFieldGraphStabilizer_inclusion D m hm K W)

/-- The entire fibre has a unique whole regular lift to the same old closed coefficient group. -/
theorem quotientFieldGraphStabilizer_lift_exists :
    ∃! q : L.quotientFieldGraphStabilizerObject D m hm K W ⟶
      L.quotientFieldFlagClosedObject D m hm K [W],
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K [W] = pullback.fst _ _ := by
  apply (L.quotientFieldGraphOrbitMap_lift_iff D m hm K W _ (pullback.fst _ _)).mpr
  exact pullback.condition.trans (L.quotientFieldGraphBasepoint_natural D m hm K W (pullback.snd _ _))

def quotientFieldGraphStabilizerFromFibre :
    L.quotientFieldGraphStabilizerObject D m hm K W ⟶
      L.quotientFieldFlagClosedObject D m hm K [W] :=
  (L.quotientFieldGraphStabilizer_lift_exists D m hm K W).choose

theorem quotientFieldGraphStabilizerFromFibre_fac :
    L.quotientFieldGraphStabilizerFromFibre D m hm K W ≫
      L.quotientFieldFlagClosedInclusion D m hm K [W] = pullback.fst _ _ :=
  (L.quotientFieldGraphStabilizer_lift_exists D m hm K W).choose_spec.1

theorem quotientFieldGraphStabilizer_to_from :
    L.quotientFieldGraphStabilizerToFibre D m hm K W ≫
      L.quotientFieldGraphStabilizerFromFibre D m hm K W = 𝟙 _ := by
  letI : Mono (L.quotientFieldFlagClosedInclusion D m hm K [W]) :=
    SchemeLinear.flagClosedInclusion_mono _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) [W]
  apply (cancel_mono (L.quotientFieldFlagClosedInclusion D m hm K [W])).mp
  rw [Category.assoc,L.quotientFieldGraphStabilizerFromFibre_fac,
    quotientFieldGraphStabilizerToFibre,pullback.lift_fst,Category.id_comp]

theorem quotientFieldGraphStabilizer_from_to :
    L.quotientFieldGraphStabilizerFromFibre D m hm K W ≫
      L.quotientFieldGraphStabilizerToFibre D m hm K W = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc,quotientFieldGraphStabilizerToFibre,pullback.lift_fst,
      L.quotientFieldGraphStabilizerFromFibre_fac,Category.id_comp]
  · exact Subsingleton.elim _ _

/-- Iso: same entire old closed coefficient group = whole graph stabilizer fibre. -/
def quotientFieldGraphStabilizerIso :
    L.quotientFieldFlagClosedObject D m hm K [W] ≅
      L.quotientFieldGraphStabilizerObject D m hm K W where
  hom := L.quotientFieldGraphStabilizerToFibre D m hm K W
  inv := L.quotientFieldGraphStabilizerFromFibre D m hm K W
  hom_inv_id := L.quotientFieldGraphStabilizer_to_from D m hm K W
  inv_hom_id := L.quotientFieldGraphStabilizer_from_to D m hm K W

/-- All FOUR exact forward/inverse projection triangles. -/
theorem quotientFieldGraphStabilizerIso_projections :
    (L.quotientFieldGraphStabilizerIso D m hm K W).hom ≫ pullback.fst _ _ =
      L.quotientFieldFlagClosedInclusion D m hm K [W] ∧
    (L.quotientFieldGraphStabilizerIso D m hm K W).hom ≫ pullback.snd _ _ = toUnit _ ∧
    (L.quotientFieldGraphStabilizerIso D m hm K W).inv ≫
      L.quotientFieldFlagClosedInclusion D m hm K [W] = pullback.fst _ _ ∧
    (L.quotientFieldGraphStabilizerIso D m hm K W).inv ≫ toUnit _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,
    L.quotientFieldGraphStabilizerFromFibre_fac D m hm K W,Subsingleton.elim _ _⟩

/-- Entire Scheme stabilizer square, with no reducedness or geometric-point substitute. -/
theorem quotientFieldGraphStabilizer_scheme_square :
    IsPullback (L.quotientFieldFlagClosedInclusion D m hm K [W]).left
      (toUnit (L.quotientFieldFlagClosedObject D m hm K [W])).left
      (L.quotientFieldGraphOrbitMap D m hm K W false).left
      (L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K))))).left := by
  have h : IsPullback (L.quotientFieldFlagClosedInclusion D m hm K [W])
      (toUnit (L.quotientFieldFlagClosedObject D m hm K [W]))
      (L.quotientFieldGraphOrbitMap D m hm K W false)
      (L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K))))) :=
    (IsPullback.of_hasPullback _ _).of_iso (L.quotientFieldGraphStabilizerIso D m hm K W).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using (L.quotientFieldGraphStabilizerIso_projections D m hm K W).2.2.1.symm)
      (by simpa using (L.quotientFieldGraphStabilizerIso_projections D m hm K W).2.2.2.symm)
      (by simp) (by simp)
  exact h.map (Over.forget _)


/-- Same old closed group structure transports along the fibre Iso. -/
def quotientFieldGraphStabilizerGroup :
    GrpObj (L.quotientFieldGraphStabilizerObject D m hm K W) := by
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K [W]) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) [W]
  exact GrpObj.ofIso (L.quotientFieldGraphStabilizerIso D m hm K W)

/-- Both whole Iso arrows are group maps of same closed stabilizer and fibre. -/
theorem quotientFieldGraphStabilizerIso_group :
    letI := L.quotientFieldGraphStabilizerGroup D m hm K W
    letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K [W]) :=
      SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) [W]
    IsMonHom (L.quotientFieldGraphStabilizerIso D m hm K W).hom ∧
      IsMonHom (L.quotientFieldGraphStabilizerIso D m hm K W).inv := by
  letI := L.quotientFieldGraphStabilizerGroup D m hm K W
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K [W]) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) [W]
  letI : IsMonHom (L.quotientFieldGraphStabilizerIso D m hm K W).hom :=
    CategoryTheory.isMonHom_ofIso (L.quotientFieldGraphStabilizerIso D m hm K W)
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _⟩

/-- The whole graph stabilizer has the old closed immersion into same group. -/
theorem quotientFieldGraphStabilizer_fst_closed :
    IsClosedImmersion (pullback.fst (L.quotientFieldGraphOrbitMap D m hm K W false)
      (L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))).left := by
  let e := L.quotientFieldGraphStabilizerIso D m hm K W
  letI : IsIso e.inv.left := by
    change IsIso (((Over.forget _).mapIso e).inv)
    infer_instance
  letI := L.quotientFieldFlagClosedInclusion_closed D m hm K [W]
  have he := congrArg (fun f => f.left)
    (L.quotientFieldGraphStabilizerIso_projections D m hm K W).2.2.1
  rw [← he]
  change IsClosedImmersion (e.inv.left ≫ (L.quotientFieldFlagClosedInclusion D m hm K [W]).left)
  infer_instance


/-- The whole stabilizer projection is a group map into same E. -/
theorem quotientFieldGraphStabilizer_fst_group :
    letI := L.quotientFieldGraphStabilizerGroup D m hm K W
    IsMonHom (pullback.fst (L.quotientFieldGraphOrbitMap D m hm K W false)
      (L.quotientFieldGraphBasepoint D m hm K W (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))) := by
  letI := L.quotientFieldGraphStabilizerGroup D m hm K W
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K [W]) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) [W]
  letI : IsMonHom (L.quotientFieldGraphStabilizerIso D m hm K W).inv :=
    (L.quotientFieldGraphStabilizerIso_group D m hm K W).2
  letI := L.quotientFieldFlagClosedInclusion_group D m hm K [W]
  rw [← (L.quotientFieldGraphStabilizerIso_projections D m hm K W).2.2.1]
  infer_instance

end LocalDensityMass.BasedLattice
