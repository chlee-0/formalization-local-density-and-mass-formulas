import LocalDensityMass.Foundations.FlatDescent.OpenPullbackCoherence
import LocalDensityMass.Foundations.FlagVarieties.GraphSheafChartCocycle

/-! The same whole carrier square discharges the old atlas localization tests. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A natural whole square identifies subobject transitions from their carrier triangles. -/
theorem wholeSubobjectIso_naturalSquare {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (σ : F ≅ G) {K E : C} (i : K ⟶ E)
    {S T U V : D} (a : F.obj K ≅ S) (b : G.obj K ≅ T)
    (c : F.obj E ≅ U) (d : G.obj E ≅ V) (u : S ⟶ U) (v : T ⟶ V) [Mono v]
    (t : S ≅ T) (ha : a.hom ≫ u = F.map i ≫ c.hom)
    (hb : b.hom ≫ v = G.map i ≫ d.hom)
    (ht : u ≫ c.inv ≫ (σ.app E).hom ≫ d.hom = t.hom ≫ v) :
    a.symm ≪≫ σ.app K ≪≫ b = t := by
  have hi : a.inv ≫ F.map i = u ≫ c.inv := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using
      (congrArg (fun z => a.inv ≫ z ≫ c.inv) ha).symm
  apply Iso.ext
  apply (cancel_mono v).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [hb, ← σ.hom.naturality_assoc, reassoc_of% hi]
  simpa only [Iso.app_hom] using ht

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- The same canonical carrier comparisons respect a commuting Scheme square. -/
theorem canonicalCarrierSheafTestChangeIso_square
    {W X Y Z : Over (NaiveOrthogonal.Base (A := k))}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : p ≫ f = q ≫ g) :
    ((Scheme.Modules.pullback p.left).mapIso
        (canonicalCarrierSheafTestChangeIso (V := V) f)).symm ≪≫
      (nativePullbackSquareIso g.left p.left f.left q.left
        (congrArg (fun v : W ⟶ Z => v.left) h)).app
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Z) Z.left.toSpecΓ) ≪≫
      (Scheme.Modules.pullback q.left).mapIso
        (canonicalCarrierSheafTestChangeIso (V := V) g) =
      canonicalCarrierSheafTestChangeIso (V := V) p ≪≫
        (canonicalCarrierSheafTestChangeIso (V := V) q).symm := by
  have he := canonicalCarrierSheafTestChangeIso_congr (V := V) (p ≫ f) (q ≫ g) h
  rw [canonicalCarrierSheafTestChangeIso_comp Z Y W g q,
    canonicalCarrierSheafTestChangeIso_comp Z X W f p,
    pullbackCongrObjIso_eq] at he
  have hh := congrArg (fun e =>
    (Scheme.Modules.pullbackComp p.left f.left).app
      (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Z) Z.left.toSpecΓ) ≪≫ e) he
  let C := pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Z) Z.left.toSpecΓ
  let a := (Scheme.Modules.pullbackComp p.left f.left).app C
  let d := (Scheme.Modules.pullbackComp q.left g.left).app C
  let e := (Scheme.Modules.pullbackCongr (congrArg (fun v : W ⟶ Z => v.left) h)).app C
  let cf := (Scheme.Modules.pullback p.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) f)
  let cg := (Scheme.Modules.pullback q.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) g)
  let cp := canonicalCarrierSheafTestChangeIso (V := V) p
  let cq := canonicalCarrierSheafTestChangeIso (V := V) q
  change a ≪≫ (e ≪≫ (d.symm ≪≫ cg ≪≫ cq)) = a ≪≫ (a.symm ≪≫ cf ≪≫ cp) at hh
  have hs : (a ≪≫ e ≪≫ d.symm) ≪≫ cg ≪≫ cq = cf ≪≫ cp := by
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc] using hh
  change cf.symm ≪≫ (a ≪≫ e ≪≫ d.symm) ≪≫ cg = cp ≪≫ cq.symm
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
    Iso.trans_refl] using congrArg (fun v => cf.symm ≪≫ v ≪≫ cq.symm) hs

/-- The proved equality-selected square retains the same whole carrier equation. -/
theorem canonicalCarrierSheafTestChangeIso_square_stable
    {W X Y Z : Over (NaiveOrthogonal.Base (A := k))}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : p ≫ f = q ≫ g) (h' : p.left ≫ f.left = q.left ≫ g.left) :
    ((Scheme.Modules.pullback p.left).mapIso
        (canonicalCarrierSheafTestChangeIso (V := V) f)).symm ≪≫
      (nativePullbackSquareIsoStable g.left p.left f.left q.left h').app
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Z) Z.left.toSpecΓ) ≪≫
      (Scheme.Modules.pullback q.left).mapIso
        (canonicalCarrierSheafTestChangeIso (V := V) g) =
      canonicalCarrierSheafTestChangeIso (V := V) p ≪≫
        (canonicalCarrierSheafTestChangeIso (V := V) q).symm := by
  rw [pullbackSquareIsoStable_eq]
  exact canonicalCarrierSheafTestChangeIso_square p q f g h

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The EXACT old atlas carrier comparisons induce the EXACT old whole overlap carrier Iso. -/
theorem atlasCarrierChartIso_overlap (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
        (atlasCarrierChartIso b).inv ≫
      (nativePullbackSquareIsoStable (basisGluedChart c)
        (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
        (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w).hom.app
          (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
        (atlasCarrierChartIso c).hom = (chartOverlapCarrierSheafIso b c).hom := by
  exact congrArg (fun e => e.hom) (canonicalCarrierSheafTestChangeIso_square_stable
    (V := V) (overlapInclusion (basisMatrix b c)) (overlapSender (basisMatrix b c))
    (basisGluedChartOver b) (basisGluedChartOver c)
    (basisGluedChartOver_isPullback b c).w (atlasOverlapSquare b c).w)

/-- The exact mixed-test transpose IS the old entire-overlap quotient test. -/
theorem atlasMixedTestOverlapArrow_eq (b c : Basis (I ⊕ J) k V) :
    atlasMixedTestOverlapArrow b c =
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafInclusion b) ≫ (chartOverlapCarrierSheafIso b c).hom ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafProjection c) := by
  simp only [atlasMixedTestOverlapArrow, atlasChartGraphIntoPulledCarrier,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% (atlasCarrierChartIso_overlap b c)]

/-- Every old mixed chart test vanishes on the whole local graph. -/
theorem atlasChartGraph_mixed_test_zero (b c : Basis (I ⊕ J) k V) :
    atlasChartGraphIntoPulledCarrier b ≫
      (Scheme.Modules.pullback (basisGluedChart b)).map (atlasChartTest c) = 0 := by
  apply (atlasMixedTest_zero_iff b c).mpr
  rw [atlasMixedTestOverlapArrow_eq]
  exact atlasOverlap_forward_quotient_zero b c

/-- The old ALL-chart localization obstruction is discharged without an added premise. -/
theorem atlasChartTestsVanish (b : Basis (I ⊕ J) k V) : AtlasChartTestsVanish b :=
  atlasChartGraph_mixed_test_zero b

/-- The same old canonical chart map is unconditionally an isomorphism. -/
theorem atlasKernelChartMap_isIso (b : Basis (I ⊕ J) k V) :
    IsIso (atlasKernelChartMap b) :=
  (atlasKernelChartMap_isIso_iff b).mpr (atlasChartTestsVanish b)

/-- The old conditional construction, now supplied with the proved ALL-chart tests. -/
def atlasKernelChartIso (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      chartGraphSheaf (k := k) (I := I) (J := J) :=
  atlasKernelChartIsoOfVanish b (atlasChartTestsVanish b)

/-- The unconditional Iso uses EXACTLY the existing old chart map. -/
theorem atlasKernelChartIso_hom (b : Basis (I ⊕ J) k V) :
    (atlasKernelChartIso b).hom = atlasKernelChartMap b := rfl

/-- Its forward whole carrier triangle is the exact canonical triangle. -/
theorem atlasKernelChartIso_hom_inclusion (b : Basis (I ⊕ J) k V) :
    (atlasKernelChartIso b).hom ≫ chartGraphSheafInclusion b =
      (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) ≫
          (atlasCarrierChartIso b).hom :=
  atlasKernelChartMap_inclusion b

/-- The unconditional inverse retains the whole old carrier inclusion. -/
theorem atlasKernelChartIso_inv_inclusion (b : Basis (I ⊕ J) k V) :
    (atlasKernelChartIso b).inv ≫ (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) =
      chartGraphSheafInclusion b ≫ (atlasCarrierChartIso b).inv :=
  atlasKernelChartInverse_inclusion b (atlasChartTestsVanish b)

/-- The local Isos induce EXACTLY the same old overlap graph transition. -/
theorem atlasKernelChartIso_overlap (b c : Basis (I ⊕ J) k V) :
    ((Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).mapIso
        (atlasKernelChartIso b)).symm ≪≫
      (nativePullbackSquareIsoStable (basisGluedChart c)
        (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
        (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w).app
          (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ≪≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).mapIso
        (atlasKernelChartIso c) = chartOverlapGraphSheafIso b c := by
  let P := Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left
  let Q := Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left
  haveI : Mono (chartGraphSheafInclusion c) := Fork.IsLimit.mono (chartGraphSheafKernel c)
  letI := basisOverlapSender_open b c
  letI := nativeOpenPullback_map_mono (overlapSender (basisMatrix b c)).left
    (chartGraphSheafInclusion c)
  apply wholeSubobjectIso_naturalSquare
    (nativePullbackSquareIsoStable (basisGluedChart c)
      (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
      (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w)
    (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
    (P.mapIso (atlasKernelChartIso b)) (Q.mapIso (atlasKernelChartIso c))
    (P.mapIso (atlasCarrierChartIso b)) (Q.mapIso (atlasCarrierChartIso c))
    (P.map (chartGraphSheafInclusion b)) (Q.map (chartGraphSheafInclusion c))
    (chartOverlapGraphSheafIso b c)
  · simpa only [Functor.mapIso_hom, Functor.comp_map, Functor.map_comp] using
      congrArg (fun z => P.map z) (atlasKernelChartIso_hom_inclusion b)
  · simpa only [Functor.mapIso_hom, Functor.comp_map, Functor.map_comp] using
      congrArg (fun z => Q.map z) (atlasKernelChartIso_hom_inclusion c)
  · change P.map (chartGraphSheafInclusion b) ≫ P.map (atlasCarrierChartIso b).inv ≫
        _ ≫ Q.map (atlasCarrierChartIso c).hom = _
    calc
      _ = P.map (chartGraphSheafInclusion b) ≫ (chartOverlapCarrierSheafIso b c).hom := by
        simpa only [Category.assoc, Iso.app_hom] using congrArg
          (fun z => P.map (chartGraphSheafInclusion b) ≫ z) (atlasCarrierChartIso_overlap b c)
      _ = _ := chartOverlapGraphSheafIso_hom_inclusion b c

end LocalDensityMass.SubspaceGraphChart
