import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernelGluing

/-! The whole cokernel and its same old local quotient comparisons. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- The cokernel has its whole universal descent property. -/
theorem wholeCokernel_desc_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {G E M : C} (i : G ⟶ E) [HasCokernel i] (f : E ⟶ M) :
    (∃! g : cokernel i ⟶ M, cokernel.π i ≫ g = f) ↔ i ≫ f = 0 := by
  constructor
  · rintro ⟨g,hg,_⟩
    rw [← hg, ← Category.assoc, cokernel.condition, zero_comp]
  · intro h
    exact ⟨cokernel.desc i f h, cokernel.π_desc i f h,
      fun g hg => (cancel_epi (cokernel.π i)).mp (hg.trans (cokernel.π_desc i f h).symm)⟩

/-- A natural whole square transports quotient projection triangles. -/
theorem wholeQuotientIso_naturalSquare_triangle {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (σ : F ≅ G) {E Q : C} (π : E ⟶ Q)
    {U V S T : D} (c : F.obj E ≅ U) (d : G.obj E ≅ V)
    (a : F.obj Q ≅ S) (b : G.obj Q ≅ T) (u : U ⟶ S) (v : V ⟶ T)
    (ha : F.map π ≫ a.hom = c.hom ≫ u)
    (hb : G.map π ≫ b.hom = d.hom ≫ v) :
    u ≫ (a.symm ≪≫ σ.app Q ≪≫ b).hom =
      (c.symm ≪≫ σ.app E ≪≫ d).hom ≫ v := by
  apply (cancel_epi c.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← reassoc_of% ha, Iso.hom_inv_id_assoc, σ.hom.naturality_assoc, hb]

/-- Both quotient triangles follow from the same whole forward triangle. -/
theorem wholeQuotientIso_inverse_triangle {C : Type*} [Category C]
    {U V S T : C} (c : U ≅ V) (a : S ≅ T) (u : U ⟶ S) (v : V ⟶ T)
    (h : u ≫ a.hom = c.hom ≫ v) : v ≫ a.inv = c.inv ≫ u := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun z => c.inv ≫ z ≫ a.inv) h).symm

/-- Transport preserves a whole quotient triangle under both endpoint comparisons. -/
theorem wholeQuotientIso_transport {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {E H Q T : C} (u : E ⟶ Q) (v : H ⟶ T)
    (c : E ≅ H) (a : Q ≅ T) (h : u ≫ a.hom = c.hom ≫ v)
    {E' H' Q' T' : D} (ce : F.obj E ≅ E') (ch : F.obj H ≅ H')
    (cq : F.obj Q ≅ Q') (ct : F.obj T ≅ T') (u' : E' ⟶ Q') (v' : H' ⟶ T')
    (hu : ce.hom ≫ u' = F.map u ≫ cq.hom)
    (hv : ch.hom ≫ v' = F.map v ≫ ct.hom) :
    u' ≫ (cq.symm ≪≫ F.mapIso a ≪≫ ct).hom =
      (ce.symm ≪≫ F.mapIso c ≪≫ ch).hom ≫ v' := by
  apply (cancel_epi ce.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [reassoc_of% hu, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, ← hv]

/-- Whole quotient cocycles descend through epi projections, with all endpoint transports. -/
theorem wholeQuotientIso_cocycle {C : Type*} [Category C]
    {E₀ E₁ E₂ E₃ E₀' E₃' Q₀ Q₁ Q₂ Q₃ Q₀' Q₃' : C}
    (r₀ : E₀ ⟶ Q₀) (r₁ : E₁ ⟶ Q₁) (r₂ : E₂ ⟶ Q₂) (r₃ : E₃ ⟶ Q₃)
    (r₀' : E₀' ⟶ Q₀') (r₃' : E₃' ⟶ Q₃') [Epi r₀]
    (a : E₀ ≅ E₁) (m : E₁ ≅ E₂) (b : E₂ ≅ E₃)
    (s : E₀' ≅ E₀) (t : E₃' ≅ E₃) (c : E₀' ≅ E₃')
    (a' : Q₀ ≅ Q₁) (m' : Q₁ ≅ Q₂) (b' : Q₂ ≅ Q₃)
    (s' : Q₀' ≅ Q₀) (t' : Q₃' ≅ Q₃) (c' : Q₀' ≅ Q₃')
    (ha : r₀ ≫ a'.hom = a.hom ≫ r₁) (hm : r₁ ≫ m'.hom = m.hom ≫ r₂)
    (hb : r₂ ≫ b'.hom = b.hom ≫ r₃) (hs : r₀' ≫ s'.hom = s.hom ≫ r₀)
    (ht : r₃' ≫ t'.hom = t.hom ≫ r₃) (hc : r₀' ≫ c'.hom = c.hom ≫ r₃')
    (he : a ≪≫ m ≪≫ b = s.symm ≪≫ c ≪≫ t) :
    a' ≪≫ m' ≪≫ b' = s'.symm ≪≫ c' ≪≫ t' := by
  have hs' := wholeQuotientIso_inverse_triangle s s' r₀' r₀ hs
  apply Iso.ext
  apply (cancel_epi r₀).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hm, hb, reassoc_of% hs', reassoc_of% hc, ht]
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    congrArg (fun e => e.hom ≫ r₃) he

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The quotient is the cokernel of the same global inclusion. -/
def atlasQuotientSheaf : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules :=
  cokernel (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))

/-- The whole global quotient arrow. -/
def atlasQuotientProjection : atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) ⟶
    atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J) :=
  cokernel.π (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))

/-- The global quotient is epimorphic. -/
theorem atlasQuotientProjection_epi :
    Epi (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J)) :=
  inferInstanceAs (Epi (cokernel.π (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))))

/-- Every whole global map descends uniquely exactly when it kills the same global graph. -/
theorem atlasQuotient_desc_iff
    (M : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules)
    (f : atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) ⟶ M) :
    (∃! g : atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J) ⟶ M,
      atlasQuotientProjection ≫ g = f) ↔ atlasKernelInclusion ≫ f = 0 :=
  wholeCokernel_desc_iff _ f

/-- The same global inclusion is the whole kernel of the quotient. -/
def atlasQuotientKernel :
    IsLimit (KernelFork.ofι (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _)) := by
  letI := atlasKernelInclusion_mono (k := k) (V := V) (I := I) (J := J)
  exact Abelian.monoIsKernelOfCokernel
    (CokernelCofork.ofπ
      (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J))
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _))
    (cokernelIsCokernel _)

/-- Every Scheme pullback preserves the whole global cokernel. -/
def atlasQuotientPullbackIsColimit {X : Scheme.{u}}
    (f : X ⟶ basisGlued (k := k) (I := I) (J := J) (V := V)) :
    IsColimit ((CokernelCofork.ofπ
      (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J))
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _)).map
      (Scheme.Modules.pullback f)) := by
  letI := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  exact CokernelCofork.mapIsColimit _ (cokernelIsCokernel _) _

/-- The old local quotient has its whole section. -/
def chartGraphSheafSection (b : Basis (I ⊕ J) k V) :
    chartQuotientSheaf (k := k) (I := I) (J := J) ⟶
      chartCarrierSheaf (k := k) (V := V) (I := I) (J := J) :=
  @pulledGraphSheafSection k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance b (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (object k I J).left (object k I J).left.toSpecΓ

/-- No quotient surjectivity is postulated: the EXACT old section splits the projection. -/
theorem chartGraphSheaf_section (b : Basis (I ⊕ J) k V) :
    chartGraphSheafSection b ≫ chartGraphSheafProjection b = 𝟙 _ :=
  @pulledGraphSheaf_section k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ

/-- The whole chart quotient is a cokernel of its old graph inclusion. -/
def chartGraphSheafCokernel (b : Basis (I ⊕ J) k V) :
    IsColimit (CokernelCofork.ofπ (chartGraphSheafProjection b) (chartGraphSheafProjection_zero b)) := by
  haveI : Epi (chartGraphSheafProjection b) :=
    epi_of_epi_fac (chartGraphSheaf_section b)
  exact Abelian.epiIsCokernelOfKernel _ (chartGraphSheafKernel b)

/-- Pulling the same global inclusion to a chart is killed by the same old entire quotient. -/
theorem atlasKernel_chart_quotient_zero (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) ≫
      (atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b = 0 := by
  rw [← Category.assoc, ← atlasKernelChartIso_hom_inclusion, Category.assoc,
    chartGraphSheafProjection_zero, comp_zero]

/-- The OLD chart quotient is the cokernel of the pulled global inclusion. -/
def atlasChartQuotientIsCokernel (b : Basis (I ⊕ J) k V) :
    IsColimit (CokernelCofork.ofπ
      ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b)
      (atlasKernel_chart_quotient_zero b)) :=
  IsCokernel.ofIso (chartGraphSheafInclusion b) (chartGraphSheafCokernel b) _ (atlasKernelChartIso b).symm
    (atlasCarrierChartIso b).symm (Iso.refl _)
    (atlasKernelChartIso_inv_inclusion b)
    (by simp only [Iso.symm_hom, CokernelCofork.π_ofπ, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])

/-- The Scheme adjunction preserves the same whole cokernel on each chart. -/
def atlasQuotientChartIsColimit (b : Basis (I ⊕ J) k V) :
    IsColimit ((CokernelCofork.ofπ
      (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J))
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _)).map
      (Scheme.Modules.pullback (basisGluedChart b))) :=
  atlasQuotientPullbackIsColimit (basisGluedChart b)

/-- Chart quotient comparison, without a flatness or compatibility premise. -/
def atlasQuotientChartIso (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      chartQuotientSheaf (k := k) (I := I) (J := J) :=
  (atlasQuotientChartIsColimit b).coconePointUniqueUpToIso (atlasChartQuotientIsCokernel b)

/-- Both local quotient triangles use the same old whole quotient arrow. -/
theorem atlasQuotientChartIso_hom_projection (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J)) ≫
      (atlasQuotientChartIso b).hom = (atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (atlasQuotientChartIsColimit b)
    (atlasChartQuotientIsCokernel b) WalkingParallelPair.one

/-- The inverse local quotient triangle retains the whole carrier. -/
theorem atlasQuotientChartIso_inv_projection (b : Basis (I ⊕ J) k V) :
    (atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b ≫ (atlasQuotientChartIso b).inv =
      (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J)) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (atlasQuotientChartIsColimit b)
    (atlasChartQuotientIsCokernel b) WalkingParallelPair.one

/-- Whole carrier Iso equality, with exactly the prior old overlap arrow. -/
theorem atlasCarrierChartIso_overlap_iso (b c : Basis (I ⊕ J) k V) :
    ((Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).mapIso
      (atlasCarrierChartIso b)).symm ≪≫
      (nativePullbackSquareIsoStable (basisGluedChart c)
        (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
        (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w).app
          (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≪≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).mapIso
        (atlasCarrierChartIso c) = chartOverlapCarrierSheafIso b c := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.mapIso_inv] using atlasCarrierChartIso_overlap b c

/-- The old quotient sheaves acquire the overlap Iso induced by the global quotient. -/
def chartOverlapQuotientSheafIso (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  ((Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).mapIso
      (atlasQuotientChartIso b)).symm ≪≫
    (nativePullbackSquareIsoStable (basisGluedChart c)
      (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
      (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w).app
        (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)) ≪≫
    (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).mapIso
      (atlasQuotientChartIso c)

/-- The whole induced quotient transition commutes with the EXACT old carrier and quotient. -/
theorem chartOverlapQuotientSheafIso_hom_projection (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafProjection b) ≫ (chartOverlapQuotientSheafIso b c).hom =
      (chartOverlapCarrierSheafIso b c).hom ≫
        (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
          (chartGraphSheafProjection c) := by
  let P := Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left
  let Q := Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left
  rw [← atlasCarrierChartIso_overlap_iso b c]
  apply wholeQuotientIso_naturalSquare_triangle
    (nativePullbackSquareIsoStable (basisGluedChart c)
      (overlapInclusion (basisMatrix b c)).left (basisGluedChart b)
      (overlapSender (basisMatrix b c)).left (atlasOverlapSquare b c).w)
    (atlasQuotientProjection (k := k) (V := V) (I := I) (J := J))
    (P.mapIso (atlasCarrierChartIso b)) (Q.mapIso (atlasCarrierChartIso c))
    (P.mapIso (atlasQuotientChartIso b)) (Q.mapIso (atlasQuotientChartIso c))
    (P.map (chartGraphSheafProjection b)) (Q.map (chartGraphSheafProjection c))
  · simpa only [Functor.map_comp, Functor.comp_map, Functor.mapIso_hom] using
      congrArg (fun z => P.map z) (atlasQuotientChartIso_hom_projection b)
  · simpa only [Functor.map_comp, Functor.comp_map, Functor.mapIso_hom] using
      congrArg (fun z => Q.map z) (atlasQuotientChartIso_hom_projection c)

/-- The inverse transition retains its whole quotient triangle. -/
theorem chartOverlapQuotientSheafIso_inv_projection (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafProjection c) ≫ (chartOverlapQuotientSheafIso b c).inv =
      (chartOverlapCarrierSheafIso b c).inv ≫
        (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
          (chartGraphSheafProjection b) :=
  wholeQuotientIso_inverse_triangle _ _ _ _ (chartOverlapQuotientSheafIso_hom_projection b c)

/-- The forward map is EXACTLY old section, entire old carrier transition, old quotient. -/
theorem chartOverlapQuotientSheafIso_hom_eq (b c : Basis (I ⊕ J) k V) :
    (chartOverlapQuotientSheafIso b c).hom =
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map (chartGraphSheafSection b) ≫
        (chartOverlapCarrierSheafIso b c).hom ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map (chartGraphSheafProjection c) := by
  let P := Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left
  have hs : P.map (chartGraphSheafSection b) ≫ P.map (chartGraphSheafProjection b) = 𝟙 _ := by
    rw [← P.map_comp, chartGraphSheaf_section, P.map_id]
  calc
    _ = (P.map (chartGraphSheafSection b) ≫ P.map (chartGraphSheafProjection b)) ≫
        (chartOverlapQuotientSheafIso b c).hom := by rw [hs, Category.id_comp]
    _ = _ := by rw [Category.assoc, chartOverlapQuotientSheafIso_hom_projection]

/-- The inverse is EXACTLY the other old section and inverse entire carrier transition. -/
theorem chartOverlapQuotientSheafIso_inv_eq (b c : Basis (I ⊕ J) k V) :
    (chartOverlapQuotientSheafIso b c).inv =
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map (chartGraphSheafSection c) ≫
        (chartOverlapCarrierSheafIso b c).inv ≫
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map (chartGraphSheafProjection b) := by
  let Q := Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left
  have hs : Q.map (chartGraphSheafSection c) ≫ Q.map (chartGraphSheafProjection c) = 𝟙 _ := by
    rw [← Q.map_comp, chartGraphSheaf_section, Q.map_id]
  calc
    _ = (Q.map (chartGraphSheafSection c) ≫ Q.map (chartGraphSheafProjection c)) ≫
        (chartOverlapQuotientSheafIso b c).inv := by rw [hs, Category.id_comp]
    _ = _ := by rw [Category.assoc, chartOverlapQuotientSheafIso_inv_projection]

/-- Pulling an old local quotient along every Scheme arrow is epi, by its exact old section. -/
theorem chartGraphSheafProjection_pullback_epi (b : Basis (I ⊕ J) k V)
    {X : Scheme.{u}} (f : X ⟶ (object k I J).left) :
    Epi ((Scheme.Modules.pullback f).map (chartGraphSheafProjection b)) := by
  have hs : (Scheme.Modules.pullback f).map (chartGraphSheafSection b) ≫
      (Scheme.Modules.pullback f).map (chartGraphSheafProjection b) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, chartGraphSheaf_section, CategoryTheory.Functor.map_id]
  exact epi_of_epi_fac hs

/-- Pullback of the constructed whole quotient transition along every Scheme test. -/
def chartPulledQuotientTransition (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  (Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).symm.app _ ≪≫
    (Scheme.Modules.pullback z.left).mapIso (chartOverlapQuotientSheafIso b c) ≪≫
      (Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app _

/-- The pulled quotient transition retains the entire old receiving projection triangle. -/
theorem chartPulledQuotientTransition_hom_projection (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafProjection b) ≫ (chartPulledQuotientTransition b c X z).hom =
      (chartPulledCarrierTransition b c X z).hom ≫
        (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).map
          (chartGraphSheafProjection c) := by
  apply wholeQuotientIso_transport (Scheme.Modules.pullback z.left)
    _ _ (chartOverlapCarrierSheafIso b c) (chartOverlapQuotientSheafIso b c)
    (chartOverlapQuotientSheafIso_hom_projection b c)
    ((Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).app _)
    ((Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app _)
    ((Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).app _)
    ((Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app _)
  · exact (Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).hom.naturality _ |>.symm
  · exact (Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).hom.naturality _ |>.symm

/-- The inverse receiving transition also retains its whole quotient triangle. -/
theorem chartPulledQuotientTransition_inv_projection (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafProjection c) ≫ (chartPulledQuotientTransition b c X z).inv =
      (chartPulledCarrierTransition b c X z).inv ≫
        (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).map
          (chartGraphSheafProjection b) :=
  wholeQuotientIso_inverse_triangle _ _ _ _ (chartPulledQuotientTransition_hom_projection b c X z)

/-- Exact equality transport on OLD whole quotient sheaves. -/
def chartQuotientPullbackCongr (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    (Scheme.Modules.pullback p.left).obj (chartQuotientSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback q.left).obj (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  nativePullbackCongrObjIso (p := p.left) (q := q.left)
    (congrArg (fun v : X ⟶ object k I J => v.left) h) _

/-- Quotient congruence retains the exact whole old projection. -/
theorem chartQuotientPullbackCongr_projection (b : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) {p q : X ⟶ object k I J} (h : p = q) :
    (Scheme.Modules.pullback p.left).map (chartGraphSheafProjection b) ≫
        (chartQuotientPullbackCongr X h).hom =
      (chartCarrierPullbackCongr (V := V) X h).hom ≫
        (Scheme.Modules.pullback q.left).map (chartGraphSheafProjection b) := by
  subst q
  simp only [chartQuotientPullbackCongr, chartCarrierPullbackCongr,
    nativePullbackCongrObjIso, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]


/-- The quotient equality transport is EXACTLY pullbackCongr.app, including both maps. -/
theorem chartQuotientPullbackCongr_eq (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    chartQuotientPullbackCongr X h =
      (Scheme.Modules.pullbackCongr (congrArg (fun v : X ⟶ object k I J => v.left) h)).app
        (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  pullbackCongrObjIso_eq _ _

/-- The quotient self-transition is the exact endpoint transport. -/
theorem chartPulledQuotientTransition_self (b : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b b)) :
    chartPulledQuotientTransition b b X z =
      chartQuotientPullbackCongr X
        (congrArg (fun v => z ≫ v) (basisSelfOverlap_sender b).symm) := by
  haveI := chartGraphSheafProjection_pullback_epi b
    (z ≫ overlapInclusion (basisMatrix b b)).left
  apply Iso.ext
  apply (cancel_epi ((Scheme.Modules.pullback
    (z ≫ overlapInclusion (basisMatrix b b)).left).map (chartGraphSheafProjection b))).mp
  rw [chartPulledQuotientTransition_hom_projection,
    chartQuotientPullbackCongr_projection, chartPulledCarrierTransition_self]

/-- The whole quotient cocycle retains all middle and endpoint transports. -/
theorem chartPulledQuotientTransition_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    chartPulledQuotientTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartQuotientPullbackCongr X (chartTriple_middle b c d X z) ≪≫
      chartPulledQuotientTransition c d X (z ≫ pullback.snd _ _) =
    (chartQuotientPullbackCongr X (chartTriple_source b c d X z)).symm ≪≫
      chartPulledQuotientTransition b d X (z ≫ basisTripleComposition b c d) ≪≫
      chartQuotientPullbackCongr X (chartTriple_target b c d X z) := by
  haveI := chartGraphSheafProjection_pullback_epi b
    ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)).left
  exact wholeQuotientIso_cocycle
    ((Scheme.Modules.pullback ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)).left).map (chartGraphSheafProjection b))
    ((Scheme.Modules.pullback ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)).left).map (chartGraphSheafProjection c))
    ((Scheme.Modules.pullback ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix c d)).left).map (chartGraphSheafProjection c))
    ((Scheme.Modules.pullback ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c d)).left).map (chartGraphSheafProjection d))
    ((Scheme.Modules.pullback ((z ≫ basisTripleComposition b c d) ≫ overlapInclusion (basisMatrix b d)).left).map (chartGraphSheafProjection b))
    ((Scheme.Modules.pullback ((z ≫ basisTripleComposition b c d) ≫ overlapSender (basisMatrix b d)).left).map (chartGraphSheafProjection d))
    _ _ _ _ _ _ _ _ _ _ _ _
    (chartPulledQuotientTransition_hom_projection b c X (z ≫ pullback.fst _ _))
    (chartQuotientPullbackCongr_projection c X (chartTriple_middle b c d X z))
    (chartPulledQuotientTransition_hom_projection c d X (z ≫ pullback.snd _ _))
    (chartQuotientPullbackCongr_projection b X (chartTriple_source b c d X z))
    (chartQuotientPullbackCongr_projection d X (chartTriple_target b c d X z))
    (chartPulledQuotientTransition_hom_projection b d X (z ≫ basisTripleComposition b c d))
    (chartPulledCarrierTransition_cocycle b c d X z)

/-- The whole quotient cocycle retains all middle and endpoint transports. -/
theorem chartPulledQuotientTransition_intersection_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    chartPulledQuotientTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartQuotientPullbackCongr X (chartIntersection_middle b c d X z) ≪≫
      chartPulledQuotientTransition c d X (z ≫ basisIntersectionNext b c d) =
    (chartQuotientPullbackCongr X (chartIntersection_source b c d X z)).symm ≪≫
      chartPulledQuotientTransition b d X (z ≫ pullback.snd _ _) ≪≫
      chartQuotientPullbackCongr X (chartIntersection_target b c d X z) := by
  haveI := chartGraphSheafProjection_pullback_epi b
    ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)).left
  exact wholeQuotientIso_cocycle
    ((Scheme.Modules.pullback ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)).left).map (chartGraphSheafProjection b))
    ((Scheme.Modules.pullback ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)).left).map (chartGraphSheafProjection c))
    ((Scheme.Modules.pullback ((z ≫ basisIntersectionNext b c d) ≫ overlapInclusion (basisMatrix c d)).left).map (chartGraphSheafProjection c))
    ((Scheme.Modules.pullback ((z ≫ basisIntersectionNext b c d) ≫ overlapSender (basisMatrix c d)).left).map (chartGraphSheafProjection d))
    ((Scheme.Modules.pullback ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix b d)).left).map (chartGraphSheafProjection b))
    ((Scheme.Modules.pullback ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix b d)).left).map (chartGraphSheafProjection d))
    _ _ _ _ _ _ _ _ _ _ _ _
    (chartPulledQuotientTransition_hom_projection b c X (z ≫ pullback.fst _ _))
    (chartQuotientPullbackCongr_projection c X (chartIntersection_middle b c d X z))
    (chartPulledQuotientTransition_hom_projection c d X (z ≫ basisIntersectionNext b c d))
    (chartQuotientPullbackCongr_projection b X (chartIntersection_source b c d X z))
    (chartQuotientPullbackCongr_projection d X (chartIntersection_target b c d X z))
    (chartPulledQuotientTransition_hom_projection b d X (z ≫ pullback.snd _ _))
    (chartPulledCarrierTransition_intersection_cocycle b c d X z)

end LocalDensityMass.SubspaceGraphChart
