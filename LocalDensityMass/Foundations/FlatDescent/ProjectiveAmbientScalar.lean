import LocalDensityMass.Foundations.GroupSchemes.ProjectiveOrbitComparison
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic
import LocalDensityMass.Foundations.GroupSchemes.OrbitAtlasRelation

/-! The punctured cone maps to the same existing ambient chart gluing. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)

/-- A whole overlap evaluation on every scheme, retaining both units. -/
def coneOverlapEvaluation {T : Over (NaiveOrthogonal.Base (A := k))}
    (q : T ⟶ symmetricCone (k := k) (V := V)) (i j : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) (hj : IsUnit (coneCoordinates b q j)) :
    T ⟶ affine (A := k) (overlapRing (k := k) i j) :=
  (NaiveOrthogonal.affineOverHomEquiv _ T).symm
    (overlapEvaluation (coneCoordinates b q) i j hi hj)

/-- Both normalizations agree in the existing glued target on every whole test scheme. -/
theorem normalizeCone_ambient_overlap {T : Over (NaiveOrthogonal.Base (A := k))}
    (q : T ⟶ symmetricCone (k := k) (V := V)) (i j : Fin n)
    (hi : IsUnit (coneCoordinates b q i)) (hj : IsUnit (coneCoordinates b q j)) :
    (normalizeCone b q i hi).left ≫ targetChartGluedChart i =
      (normalizeCone b q j hj).left ≫ targetChartGluedChart j := by
  have hl : ∀ i j (hi : IsUnit (coneCoordinates b q i))
      (hj : IsUnit (coneCoordinates b q j)),
      coneOverlapEvaluation b q i j hi hj ≫
        localizationInclusion (k := k) (coordinate i j) = normalizeCone b q i hi := by
    intro i j hi hj
    apply (NaiveOrthogonal.affineOverHomEquiv _ T).injective
    change NaiveOrthogonal.affineOverHomEquiv _ T
      (coneOverlapEvaluation b q i j hi hj ≫ affineMap (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j))) = _
    rw [ComponentAffine.coordinates_spec_comp,coneOverlapEvaluation,Equiv.apply_symm_apply,
      normalizeCone,Equiv.apply_symm_apply]
    apply chartHom_ext i
    intro l
    change overlapEvaluation (k := k) (coneCoordinates b q) i j hi hj (overlapCoordinate i j l) = _
    rw [overlapEvaluation_coordinate,evaluate_coordinate]
  have ht : coneOverlapEvaluation b q i j hi hj ≫ (overlapSchemeIso (k := k) i j).hom =
      coneOverlapEvaluation b q j i hj hi := by
    apply (NaiveOrthogonal.affineOverHomEquiv _ T).injective
    rw [overlapSchemeIso,ComponentAffine.coordinates_spec_comp,coneOverlapEvaluation,
      Equiv.apply_symm_apply,coneOverlapEvaluation,Equiv.apply_symm_apply]
    exact overlapEvaluation_transition _ _ _ _ _
  have h := congrArg (fun f => (coneOverlapEvaluation b q i j hi hj).left ≫ f)
    (targetChartGluedChart_overlap (k := k) i j)
  rw [← Category.assoc,← Category.assoc,← Over.comp_left,ht] at h
  change _ = _ at h
  have hli := congrArg (fun f => f.left ≫ targetChartGluedChart i) (hl i j hi hj)
  have hlj := congrArg (fun f => f.left ≫ targetChartGluedChart j) (hl j i hj hi)
  exact hli.symm.trans (h.symm.trans hlj)

/-- The same Ui inclusion into U is an open immersion. -/
instance coordinateToPunctured_open (i : Fin n) :
    IsOpenImmersion (coordinateToPunctured b i).left := by
  have h := congrArg (fun f => f.left) (coordinateToPunctured_inclusion b i)
  simp only [Over.comp_left] at h
  haveI : IsOpenImmersion ((coordinateToPunctured b i).left ≫
      (puncturedConeInclusion b).left) := by
    rw [h]
    change IsOpenImmersion (coneCoordinateOpen b i).ι
    infer_instance
  letI := puncturedConeInclusion_isOpenImmersion b
  exact IsOpenImmersion.of_comp (coordinateToPunctured b i).left
    (puncturedConeInclusion b).left

/-- The coordinate opens jointly cover U, including the empty-rank case. -/
theorem coordinateToPunctured_joint (x : (puncturedCone b).left) :
    ∃ i : Fin n, ∃ y : (coneCoordinateChart b i).left,
      (coordinateToPunctured b i).left y = x := by
  obtain ⟨i,hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp x.property
  refine ⟨i,⟨x.val,hi⟩,?_⟩
  apply (puncturedConeOpen b).ι.injective
  have h := congrArg (fun f => f.left) (coordinateToPunctured_inclusion b i)
  exact congrArg (fun f => f ⟨x.val,hi⟩) h

/-- A cover with precisely the old coordinate-normalization sources. -/
abbrev puncturedCoordinateCover : (puncturedCone b).left.OpenCover :=
  OpenAtlasCartesian.chartCover (fun i => (coneCoordinateChart b i).left)
    (fun i => (coordinateToPunctured b i).left) (coordinateToPunctured_joint b)

/-- Whole pair compatibility of the cover, with no field-test reduction. -/
theorem coordinateProjection_ambient_pair (i j : Fin n) :
    pullback.fst (coordinateToPunctured b i).left (coordinateToPunctured b j).left ≫
      (coordinateProjection b i).left ≫ targetChartGluedChart i =
    pullback.snd (coordinateToPunctured b i).left (coordinateToPunctured b j).left ≫
      (coordinateProjection b j).left ≫ targetChartGluedChart j := by
  let P := pullback (coordinateToPunctured b i).left (coordinateToPunctured b j).left
  let T : Over (NaiveOrthogonal.Base (A := k)) := Over.mk
    (pullback.fst (coordinateToPunctured b i).left (coordinateToPunctured b j).left ≫
      (coneCoordinateChart b i).hom)
  let a : T ⟶ coneCoordinateChart b i := Over.homMk (pullback.fst _ _) rfl
  let c : T ⟶ coneCoordinateChart b j := Over.homMk (pullback.snd _ _) (by
    change pullback.snd (coordinateToPunctured b i).left (coordinateToPunctured b j).left ≫
      (coneCoordinateChart b j).hom = pullback.fst _ _ ≫ (coneCoordinateChart b i).hom
    rw [← (coordinateToPunctured b j).w,← (coordinateToPunctured b i).w,
      ← Category.assoc,← Category.assoc,pullback.condition])
  have h : a ≫ coneCoordinateInclusion b i = c ≫ coneCoordinateInclusion b j := by
    apply Over.OverMorphism.ext
    have hh := congrArg (fun f => f ≫ (puncturedConeInclusion b).left)
      (pullback.condition (f := (coordinateToPunctured b i).left)
        (g := (coordinateToPunctured b j).left))
    change pullback.fst (coordinateToPunctured b i).left (coordinateToPunctured b j).left ≫
      (coneCoordinateInclusion b i).left = pullback.snd _ _ ≫ (coneCoordinateInclusion b j).left
    simpa only [Category.assoc,← Over.comp_left,coordinateToPunctured_inclusion] using hh
  have hj : IsUnit (coneCoordinates b (a ≫ coneCoordinateInclusion b i) j) := by
    rw [h]
    exact coneCoordinateTest_isUnit b j c
  have he := normalizeCone_ambient_overlap b (a ≫ coneCoordinateInclusion b i) i j
    (coneCoordinateTest_isUnit b i a) hj
  rw [← coneNormalize_chart b i a] at he
  have hc : normalizeCone b (a ≫ coneCoordinateInclusion b i) j hj =
      c ≫ coordinateProjection b j := by
    apply normalizedHom_ext j
    rw [normalizeCone_coordinates,coordinateProjection,coneNormalize_chart,normalizeCone_coordinates]
    exact ratios_congr (congrArg (coneCoordinates b) h) j _ _
  rw [hc] at he
  exact he

/-- The whole regular map U→the EXISTING ambient gluing. -/
def puncturedAmbientMap : (puncturedCone b).left ⟶ targetChartGlued (k := k) (n := n) :=
  (puncturedCoordinateCover b).glueMorphisms
    (fun i => (coordinateProjection b i).left ≫ targetChartGluedChart i)
    (coordinateProjection_ambient_pair b)

theorem puncturedAmbientMap_chart (i : Fin n) :
    (coordinateToPunctured b i).left ≫ puncturedAmbientMap b =
      (coordinateProjection b i).left ≫ targetChartGluedChart i :=
  (puncturedCoordinateCover b).ι_glueMorphisms _ _ i

/-- The global map has the same Spec k structural triangle. -/
theorem puncturedAmbientMap_base :
    puncturedAmbientMap b ≫ targetChartGluedBase = (puncturedCone b).hom := by
  apply (puncturedCoordinateCover b).hom_ext
  intro i
  change Fin n at i
  change (coordinateToPunctured b i).left ≫ _ = (coordinateToPunctured b i).left ≫ _
  rw [← Category.assoc,puncturedAmbientMap_chart,Category.assoc,targetChartGluedChart_base]
  exact (coordinateProjection b i).w.trans (coordinateToPunctured b i).w.symm

/-- The whole map over Spec k; no new projective object is introduced. -/
def puncturedAmbientMapOver : puncturedCone b ⟶ Over.mk (targetChartGluedBase (k := k) (n := n)) :=
  Over.homMk (puncturedAmbientMap b) (puncturedAmbientMap_base b)

/-- Chart restrictions uniquely characterize the global regular map. -/
theorem puncturedAmbientMap_unique (f : (puncturedCone b).left ⟶ targetChartGlued (k := k) (n := n))
    (hf : ∀ i, (coordinateToPunctured b i).left ≫ f =
      (coordinateProjection b i).left ≫ targetChartGluedChart i) : f = puncturedAmbientMap b := by
  apply (puncturedCoordinateCover b).hom_ext
  intro i
  change Fin n at i
  exact (hf i).trans (puncturedAmbientMap_chart b i).symm

/-- The old ambient chart as a morphism over the same base. -/
def ambientChartOver (i : Fin n) : affine (A := k) (chartRing (k := k) i) ⟶
    Over.mk (targetChartGluedBase (k := k) (n := n)) :=
  Over.homMk (targetChartGluedChart i) (targetChartGluedChart_base i)

theorem puncturedAmbientMapOver_chart (i : Fin n) :
    coordinateToPunctured b i ≫ puncturedAmbientMapOver b =
      coordinateProjection b i ≫ ambientChartOver i :=
  Over.OverMorphism.ext (puncturedAmbientMap_chart b i)

/-- On every unit-coordinate test, the whole global map is the old normalization. -/
theorem puncturedAmbientMap_normalize {T : Over (NaiveOrthogonal.Base (A := k))}
    (q : T ⟶ puncturedCone b) (i : Fin n)
    (hi : IsUnit (coneCoordinates b (q ≫ puncturedConeInclusion b) i)) :
    q ≫ puncturedAmbientMapOver b =
      normalizeCone b (q ≫ puncturedConeInclusion b) i hi ≫ ambientChartOver i := by
  let l := coneCoordinateLift b (q ≫ puncturedConeInclusion b) i hi
  have hl : l ≫ coordinateToPunctured b i = q := by
    apply (cancel_mono (puncturedConeInclusion b)).mp
    rw [Category.assoc,coordinateToPunctured_inclusion,coneCoordinateLift_fac]
  have hn : l ≫ coordinateProjection b i =
      normalizeCone b (q ≫ puncturedConeInclusion b) i hi := by
    simp only [coordinateProjection,coneNormalize_chart,l,coneCoordinateLift_fac]
  calc
    _ = (l ≫ coordinateToPunctured b i) ≫ puncturedAmbientMapOver b :=
      congrArg (fun f => f ≫ puncturedAmbientMapOver b) hl.symm
    _ = (l ≫ coordinateProjection b i) ≫ ambientChartOver i := by
      rw [Category.assoc,puncturedAmbientMapOver_chart,← Category.assoc]
    _ = _ := congrArg (fun f => f ≫ ambientChartOver i) hn

/-- Whole local scalar restriction into the same punctured cone. -/
theorem coordinateScalarAction_punctured {T : Over (NaiveOrthogonal.Base (A := k))}
    (i : Fin n) (s : T ⟶ Unitriangular.glObject k 1) (q : T ⟶ coneCoordinateChart b i) :
    (lift s q ≫ coordinateScalarAction b i) ≫ coordinateToPunctured b i =
      lift s (q ≫ coordinateToPunctured b i) ≫ regularScalarPuncturedAction b := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [Category.assoc,coordinateToPunctured_inclusion,coordinateScalarAction_on_tests,
    regularScalarPuncturedAction_on_tests,puncturedConeRescale_fac,
    Category.assoc,coordinateToPunctured_inclusion]

/-- Pull back the Ui cover along any scheme map. No global coordinate unit is assumed. -/
def puncturedCoordinatePullbackMap {T : Over (NaiveOrthogonal.Base (A := k))}
    (q : T ⟶ puncturedCone b) (i : Fin n) :
    OrbitAtlasRelation.coverObject T ((puncturedCoordinateCover b).pullback₁ q.left) i ⟶
      coneCoordinateChart b i :=
  Over.homMk (pullback.snd q.left (coordinateToPunctured b i).left) (by
    change pullback.snd q.left (coordinateToPunctured b i).left ≫
      (coneCoordinateChart b i).hom = pullback.fst _ _ ≫ T.hom
    rw [← (coordinateToPunctured b i).w,← Category.assoc,← pullback.condition,
      Category.assoc,q.w])

theorem puncturedCoordinatePullbackMap_triangle {T : Over (NaiveOrthogonal.Base (A := k))}
    (q : T ⟶ puncturedCone b) (i : Fin n) :
    puncturedCoordinatePullbackMap b q i ≫ coordinateToPunctured b i =
      OrbitAtlasRelation.coverInclusion T ((puncturedCoordinateCover b).pullback₁ q.left) i ≫ q :=
  Over.OverMorphism.ext pullback.condition.symm

/-- Whole scalar invariance on every scheme, by its coordinate cover. -/
theorem puncturedAmbientMap_invariant_tests {T : Over (NaiveOrthogonal.Base (A := k))}
    (s : T ⟶ Unitriangular.glObject k 1) (q : T ⟶ puncturedCone b) :
    (lift s q ≫ regularScalarPuncturedAction b) ≫ puncturedAmbientMapOver b =
      q ≫ puncturedAmbientMapOver b := by
  apply OrbitAtlasRelation.cover_hom_ext ((puncturedCoordinateCover b).pullback₁ q.left)
  change ∀ i : Fin n, _
  intro i
  let e := OrbitAtlasRelation.coverInclusion T ((puncturedCoordinateCover b).pullback₁ q.left) i
  let p := puncturedCoordinatePullbackMap b q i
  have hp : p ≫ coordinateToPunctured b i = e ≫ q :=
    puncturedCoordinatePullbackMap_triangle b q i
  have hc := coordinateScalarAction_punctured b i (e ≫ s) p
  rw [hp,← comp_lift,Category.assoc] at hc
  change e ≫ ((lift s q ≫ regularScalarPuncturedAction b) ≫ puncturedAmbientMapOver b) =
    e ≫ (q ≫ puncturedAmbientMapOver b)
  have hi : (lift (e ≫ s) p ≫ coordinateScalarAction b i) ≫ coordinateProjection b i =
      p ≫ coordinateProjection b i := by
    rw [Category.assoc,coordinateProjection_invariant,lift_snd_assoc]
  calc
    _ = ((lift (e ≫ s) p ≫ coordinateScalarAction b i) ≫ coordinateToPunctured b i) ≫
        puncturedAmbientMapOver b := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ puncturedAmbientMapOver b) hc.symm
    _ = ((lift (e ≫ s) p ≫ coordinateScalarAction b i) ≫ coordinateProjection b i) ≫
        ambientChartOver i := by
      simpa only [Category.assoc] using congrArg
        (fun f => (lift (e ≫ s) p ≫ coordinateScalarAction b i) ≫ f)
        (puncturedAmbientMapOver_chart b i)
    _ = (p ≫ coordinateProjection b i) ≫ ambientChartOver i := congrArg (fun f => f ≫ _) hi
    _ = (p ≫ coordinateToPunctured b i) ≫ puncturedAmbientMapOver b := by
      simpa only [Category.assoc] using congrArg (fun f => p ≫ f)
        (puncturedAmbientMapOver_chart b i).symm
    _ = _ := by rw [hp,Category.assoc]

/-- The universal scalar action is invariant as an entire regular morphism. -/
theorem puncturedAmbientMap_invariant :
    regularScalarPuncturedAction b ≫ puncturedAmbientMapOver b =
      snd (Unitriangular.glObject k 1) (puncturedCone b) ≫ puncturedAmbientMapOver b := by
  simpa only [lift_fst_snd,Category.id_comp] using
    puncturedAmbientMap_invariant_tests b (fst _ _) (snd _ _)

/-- Local sections of the same whole map over every old target chart. -/
def ambientLocalSection (i : Fin n) : affine (A := k) (chartRing (k := k) i) ⟶ puncturedCone b :=
  coordinateSection b i ≫ coordinateToPunctured b i

theorem ambientLocalSection_triangle (i : Fin n) :
    ambientLocalSection b i ≫ puncturedAmbientMapOver b = ambientChartOver i := by
  rw [ambientLocalSection,Category.assoc,puncturedAmbientMapOver_chart,← Category.assoc,
    coordinateSection_projection,Category.id_comp]

/-- Local sections give surjectivity on all scheme points. -/
theorem puncturedAmbientMap_surjective : Surjective (puncturedAmbientMap b) := by
  constructor
  intro x
  obtain ⟨i,y,hy⟩ := targetChartGluedChart_joint (k := k) x
  refine ⟨(ambientLocalSection b i).left y,?_⟩
  have h := congrArg (fun f => f.left) (ambientLocalSection_triangle b i)
  change (ambientLocalSection b i).left ≫ puncturedAmbientMap b = targetChartGluedChart i at h
  rw [← Scheme.Hom.comp_apply,h]
  exact hy

/-- Categorical epimorphism follows from local sections and the atlas. -/
theorem puncturedAmbientMap_epi : Epi (puncturedAmbientMap b) := by
  constructor
  intro Z f g h
  apply (targetChartGlueData (k := k) (n := n)).openCover.hom_ext
  intro i
  have ht := congrArg (fun f => f.left) (ambientLocalSection_triangle b i.down)
  change (ambientLocalSection b i.down).left ≫ puncturedAmbientMap b = targetChartGluedChart i.down at ht
  change targetChartGluedChart i.down ≫ f = targetChartGluedChart i.down ≫ g
  have he := congrArg (fun t => (ambientLocalSection b i.down).left ≫ t) h
  simpa only [← Category.assoc,Over.comp_left,ht] using he


variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)
  (hv : PrimitiveProjective.Primitive v)

/-- The same old source restriction factors the punctured orbit. -/
theorem orbitCoordinate_punctured (i : Fin n) :
    orbitCoordinateRestriction b E r v i ≫ coordinateToPunctured b i =
      orbitCoordinateInclusion b E r v i ≫ puncturedConeOrbit b E r v hv := by
  apply (cancel_mono (puncturedConeInclusion b)).mp
  rw [Category.assoc,coordinateToPunctured_inclusion,orbitCoordinateRestriction_triangle,
    Category.assoc,puncturedConeOrbit_triangle]

/-- The global punctured map recovers the entire old chart. -/
theorem puncturedAmbientMap_orbit_chart (i : Fin n) :
    (orbitCoordinateInclusion b E r v i).left ≫ (puncturedConeOrbit b E r v hv).left ≫
      puncturedAmbientMap b = orbitSourceOpenChart E b r v i ≫ targetChartGluedChart i := by
  have h := congrArg (fun f => f.left ≫ puncturedAmbientMap b)
    (orbitCoordinate_punctured b E r v hv i)
  simp only [Over.comp_left,Category.assoc,puncturedAmbientMap_chart] at h
  rw [← h,← Category.assoc,← Over.comp_left]
  exact congrArg (fun f => f ≫ targetChartGluedChart i)
    (orbitNormalization_eq_old b E r v i)

end LocalDensityMass.RepresentationProjectiveCharts
