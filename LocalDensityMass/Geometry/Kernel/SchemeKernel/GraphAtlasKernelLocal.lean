import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernel

/-! Localizing the same global atlas kernel along its open charts. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Restriction has EXACTLY the old underlying abelian presheaf restricted to image opens. -/
def nativeRestrictionToPresheafIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf X ≅
      Scheme.Modules.toPresheaf Y ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.opensFunctor.op := Iso.refl _

/-- Pullback along an open immersion preserves limits. -/
theorem nativeOpenPullback_preservesLimits {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesLimitsOfSize.{u, u} (Scheme.Modules.pullback f) := by
  haveI : ReflectsLimitsOfSize.{u, u} (Scheme.Modules.toPresheaf X) :=
    reflectsLimits_of_reflectsIsomorphisms
  haveI : PreservesLimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf X) :=
    ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} hc => ⟨by
      apply evaluationJointlyReflectsLimits
      intro U
      change IsLimit (((Scheme.Modules.toPresheaf Y) ⋙
        (evaluation _ AddCommGrpCat.{u}).obj (f.opensFunctor.op.obj U)).mapCone c)
      exact isLimitOfPreserves ((evaluation _ AddCommGrpCat.{u}).obj
        (f.opensFunctor.op.obj U)) (isLimitOfPreserves (Scheme.Modules.toPresheaf Y) hc)⟩⟩⟩⟩
  haveI : PreservesLimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor f) :=
    preservesLimits_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf X)
  exact preservesLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback f)

/-- A whole product remains a jointly detecting family under a limit-preserving functor. -/
theorem wholeMappedProduct_zero_iff {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {ι : Type*} {Q : ι → C} [HasProduct Q]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimit (Discrete.functor Q) F]
    {E : C} {M : D} (q : ∀ i, E ⟶ Q i) (f : M ⟶ F.obj E) :
    f ≫ F.map (Pi.lift q) = 0 ↔ ∀ i, f ≫ F.map (q i) = 0 := by
  constructor
  · intro h i
    have hh := congrArg (fun v => v ≫ F.map (Pi.π Q i)) h
    simpa only [Category.assoc, ← F.map_comp, limit.lift_π, Fan.mk_π_app, zero_comp] using hh
  · intro h
    apply (isLimitOfPreserves F (limit.isLimit (Discrete.functor Q))).hom_ext
    intro i
    change (f ≫ F.map (Pi.lift q)) ≫ F.map (Pi.π Q i.as) = 0 ≫ F.map (Pi.π Q i.as)
    simpa only [Category.assoc, ← F.map_comp, limit.lift_π,
      Fan.mk_π_app, zero_comp] using h i.as

/-- Whole inverse maps are determined by their carrier triangles. -/
def wholeCarrierFactorIso {C : Type*} [Category C] {K G E H : C}
    (i : K ⟶ E) (j : G ⟶ H) [Mono i] [Mono j] (c : E ≅ H)
    (f : K ⟶ G) (g : G ⟶ K) (hf : f ≫ j = i ≫ c.hom)
    (hg : g ≫ i = j ≫ c.inv) : K ≅ G where
  hom := f
  inv := g
  hom_inv_id := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
      c.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc,
      c.inv_hom_id, Category.comp_id, Category.id_comp]

/-- A monic counit reflects the zero equation of a transposed whole self test. -/
theorem wholeAdjointSelfTest_zero {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {F : C ⥤ D} {R : D ⥤ C}
    (adj : F ⊣ R) {E : C} {M Q : D} (t : F.obj E ⟶ Q)
    [Mono (adj.counit.app Q)] (s : M ⟶ F.obj E) (h : s ≫ t = 0) :
    s ≫ F.map (adj.homEquiv E Q t) = 0 := by
  have ht : F.map (adj.homEquiv E Q t) ≫ adj.counit.app Q = t := by
    simpa only [Adjunction.homEquiv_counit] using (adj.homEquiv E Q).symm_apply_apply t
  apply (cancel_mono (adj.counit.app Q)).mp
  rw [Category.assoc, ht, h, zero_comp]

/-- The image/preimage identity in an open cartesian square, including all points. -/
theorem nativeOpenSquare_image_preimage {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q] (h : IsPullback p q f g) (U : X.Opens) :
    g ⁻¹ᵁ (f ''ᵁ U) = q ''ᵁ (p ⁻¹ᵁ U) := by
  let ht := h.map Scheme.forgetToTop
  apply TopologicalSpace.Opens.ext
  ext y
  change (∃ x, x ∈ U ∧ f x = g y) ↔ ∃ w, p w ∈ U ∧ q w = y
  constructor
  · rintro ⟨x, hx, hxy⟩
    let a : TopCat.of PUnit.{u + 1} ⟶ Scheme.forgetToTop.obj X :=
      TopCat.ofHom ⟨fun _ => x, continuous_const⟩
    let b : TopCat.of PUnit.{u + 1} ⟶ Scheme.forgetToTop.obj Y :=
      TopCat.ofHom ⟨fun _ => y, continuous_const⟩
    have hab : a ≫ f.base = b ≫ g.base := by ext t; exact hxy
    let z := ht.lift a b hab
    have hp : p (z PUnit.unit) = x :=
      congrArg (fun v : TopCat.of PUnit.{u + 1} ⟶ Scheme.forgetToTop.obj X => v PUnit.unit)
        (ht.lift_fst a b hab)
    have hq : q (z PUnit.unit) = y :=
      congrArg (fun v : TopCat.of PUnit.{u + 1} ⟶ Scheme.forgetToTop.obj Y => v PUnit.unit)
        (ht.lift_snd a b hab)
    exact ⟨z PUnit.unit, hp ▸ hx, hq⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨p w, hw, congrArg (fun v : W ⟶ Z => v w) h.w⟩

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The same old whole chart inclusion is killed by its quotient. -/
theorem chartGraphSheafProjection_zero (b : Basis (I ⊕ J) k V) :
    chartGraphSheafInclusion b ≫ chartGraphSheafProjection b = 0 :=
  @pulledGraphSheaf_zero k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b
    (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ

/-- On the entire old overlap the first graph kills the second old whole quotient. -/
theorem atlasOverlap_forward_quotient_zero (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafInclusion b) ≫ (chartOverlapCarrierSheafIso b c).hom ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafProjection c) = 0 := by
  rw [← Category.assoc, chartOverlapGraphSheafIso_hom_inclusion, Category.assoc,
    ← Functor.map_comp, chartGraphSheafProjection_zero, Functor.map_zero, comp_zero]

/-- The inverse whole old overlap triangle kills the first chart quotient as well. -/
theorem atlasOverlap_inverse_quotient_zero (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafInclusion c) ≫ (chartOverlapCarrierSheafIso b c).inv ≫
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafProjection b) = 0 := by
  rw [← Category.assoc, chartOverlapGraphSheafIso_inv_inclusion, Category.assoc,
    ← Functor.map_comp, chartGraphSheafProjection_zero, Functor.map_zero, comp_zero]

/-- The same OLD chart overlap supplies the exact open domains needed for mixed-test base change. -/
theorem atlasOverlap_image_preimage (b c : Basis (I ⊕ J) k V) (U : (object k I J).left.Opens) :
    letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
    letI : IsOpenImmersion (overlapSender (basisMatrix b c)).left := basisOverlapSender_open b c
    (basisGluedChart c) ⁻¹ᵁ ((basisGluedChart b) ''ᵁ U) =
      (overlapSender (basisMatrix b c)).left ''ᵁ
        ((overlapInclusion (basisMatrix b c)).left ⁻¹ᵁ U) := by
  letI := basisGluedChart_open b
  letI := basisOverlapSender_open b c
  exact nativeOpenSquare_image_preimage
    (overlapInclusion (basisMatrix b c)).left (overlapSender (basisMatrix b c)).left
    (basisGluedChart b) (basisGluedChart c)
    ((basisGluedChartOver_isPullback b c).map (Over.forget _)) U

/-- Open-chart pullback preserves the whole global kernel fork. -/
def atlasKernelChartIsLimit (b : Basis (I ⊕ J) k V) :
    IsLimit ((KernelFork.ofι
      (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
      (show atlasKernelInclusion ≫ atlasAllChartTest = 0 from kernel.condition _)).map
        (Scheme.Modules.pullback (basisGluedChart b))) := by
  letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
  letI := nativeOpenPullback_preservesLimits (basisGluedChart b)
  exact KernelFork.mapIsLimit _ (kernelIsKernel _) _

/-- The local graph inclusion, with the EXACT inverse old canonical carrier comparison. -/
def atlasChartGraphIntoPulledCarrier (b : Basis (I ⊕ J) k V) :
    chartGraphSheaf (k := k) (I := I) (J := J) ⟶
      (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :=
  chartGraphSheafInclusion b ≫ (atlasCarrierChartIso b).inv

/-- Precise unresolved local obstruction: the old graph must kill EACH restricted old chart test. -/
def AtlasChartTestsVanish (b : Basis (I ⊕ J) k V) : Prop :=
  ∀ c : Basis (I ⊕ J) k V,
    atlasChartGraphIntoPulledCarrier b ≫
      (Scheme.Modules.pullback (basisGluedChart b)).map (atlasChartTest c) = 0

/-- The all-chart vanishing condition is EXACTLY the single pulled product equation. -/
theorem atlasChartTestsVanish_iff (b : Basis (I ⊕ J) k V) :
    AtlasChartTestsVanish b ↔ atlasChartGraphIntoPulledCarrier b ≫
      (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasAllChartTest (k := k) (V := V) (I := I) (J := J)) = 0 := by
  letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
  letI := nativeOpenPullback_preservesLimits (basisGluedChart b)
  exact (wholeMappedProduct_zero_iff (Scheme.Modules.pullback (basisGluedChart b))
    atlasChartTest (atlasChartGraphIntoPulledCarrier b)).symm

/-- Local inverse supplied by the pulled kernel, conditional on the explicit tests. -/
def atlasKernelChartInverse (b : Basis (I ⊕ J) k V) (h : AtlasChartTestsVanish b) :
    chartGraphSheaf (k := k) (I := I) (J := J) ⟶
      (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) :=
  (KernelFork.IsLimit.lift' (atlasKernelChartIsLimit b)
    (atlasChartGraphIntoPulledCarrier b) ((atlasChartTestsVanish_iff b).mp h)).val

/-- The conditional inverse has the whole inverse carrier triangle. -/
theorem atlasKernelChartInverse_inclusion (b : Basis (I ⊕ J) k V)
    (h : AtlasChartTestsVanish b) :
    atlasKernelChartInverse b h ≫ (Scheme.Modules.pullback (basisGluedChart b)).map
      (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) =
      chartGraphSheafInclusion b ≫ (atlasCarrierChartIso b).inv :=
  (KernelFork.IsLimit.lift' (atlasKernelChartIsLimit b) _
    ((atlasChartTestsVanish_iff b).mp h)).property

/-- Whole chart Iso with exact old comparison hom, under the explicit all-test condition. -/
def atlasKernelChartIsoOfVanish (b : Basis (I ⊕ J) k V) (h : AtlasChartTestsVanish b) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      chartGraphSheaf (k := k) (I := I) (J := J) := by
  letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
  letI := atlasKernelInclusion_mono (k := k) (V := V) (I := I) (J := J)
  letI := nativeOpenPullback_map_mono (basisGluedChart b)
    (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
  haveI : Mono (chartGraphSheafInclusion b) := Fork.IsLimit.mono (chartGraphSheafKernel b)
  exact wholeCarrierFactorIso _ _ (atlasCarrierChartIso b) (atlasKernelChartMap b)
    (atlasKernelChartInverse b h) (atlasKernelChartMap_inclusion b)
      (atlasKernelChartInverse_inclusion b h)

/-- The same existing local comparison is an Iso IFF all explicitly retained old tests vanish. -/
theorem atlasKernelChartMap_isIso_iff (b : Basis (I ⊕ J) k V) :
    IsIso (atlasKernelChartMap b) ↔ AtlasChartTestsVanish b := by
  constructor
  · intro h
    letI := h
    have hi : inv (atlasKernelChartMap b) ≫
        (Scheme.Modules.pullback (basisGluedChart b)).map
          (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) =
        chartGraphSheafInclusion b ≫ (atlasCarrierChartIso b).inv := by
      apply (cancel_epi (atlasKernelChartMap b)).mp
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc, atlasKernelChartMap_inclusion,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply (atlasChartTestsVanish_iff b).mpr
    have hz : atlasKernelInclusion (k := k) (V := V) (I := I) (J := J) ≫
        atlasAllChartTest = 0 := kernel.condition _
    have hk : (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) ≫
        (Scheme.Modules.pullback (basisGluedChart b)).map atlasAllChartTest = 0 := by
      simpa only [Functor.map_comp, Functor.map_zero] using
        congrArg (fun z => (Scheme.Modules.pullback (basisGluedChart b)).map z) hz
    rw [atlasChartGraphIntoPulledCarrier, ← hi, Category.assoc, hk, comp_zero]
  · intro h
    exact inferInstanceAs (IsIso (atlasKernelChartIsoOfVanish b h).hom)

/-- The self-chart member of the ALL-test obstruction vanishes UNCONDITIONALLY. -/
theorem atlasChartGraph_self_test_zero (b : Basis (I ⊕ J) k V) :
    atlasChartGraphIntoPulledCarrier b ≫
      (Scheme.Modules.pullback (basisGluedChart b)).map (atlasChartTest b) = 0 := by
  letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
  exact wholeAdjointSelfTest_zero
    (Scheme.Modules.pullbackPushforwardAdjunction (basisGluedChart b))
    ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b)
    (atlasChartGraphIntoPulledCarrier b)
    (by simpa only [atlasChartGraphIntoPulledCarrier, Category.assoc,
      Iso.inv_hom_id_assoc] using chartGraphSheafProjection_zero b)

end LocalDensityMass.SubspaceGraphChart
