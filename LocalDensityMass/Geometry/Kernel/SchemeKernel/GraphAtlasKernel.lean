import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTransitionTestChange

/-! The global kernel of all old chart quotient tests in the same ambient carrier.
Its local comparison maps do not yet assert that chart restriction is an isomorphism. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A kernel represents whole maps killed by the given arrow. -/
theorem wholeKernel_lift_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {E Q M : C} (q : E ⟶ Q) [HasKernel q] (f : M ⟶ E) :
    (∃! g : M ⟶ kernel q, g ≫ kernel.ι q = f) ↔ f ≫ q = 0 := by
  constructor
  · rintro ⟨g, hg, _⟩
    rw [← hg, Category.assoc, kernel.condition, comp_zero]
  · intro h
    exact ⟨kernel.lift q f h, kernel.lift_ι q f h,
      fun g hg => (cancel_mono (kernel.ι q)).mp (hg.trans (kernel.lift_ι q f h).symm)⟩

/-- Killing the product arrow is equivalent to killing every whole component. -/
theorem wholeProduct_zero_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {ι : Type*} {Q : ι → C} [HasProduct Q] {E M : C} (q : ∀ i, E ⟶ Q i) (f : M ⟶ E) :
    f ≫ Pi.lift q = 0 ↔ ∀ i, f ≫ q i = 0 := by
  constructor
  · intro h i
    have hh := congrArg (fun v => v ≫ Pi.π Q i) h
    simpa only [Category.assoc, limit.lift_π, Fan.mk_π_app, zero_comp] using hh
  · intro h
    apply Pi.hom_ext
    intro i
    simpa only [Category.assoc, limit.lift_π, Fan.mk_π_app, zero_comp] using h i

/-- Adjoint transposition retains both whole maps and their zero condition. -/
theorem wholeAdjoint_zero_iff {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {F : C ⥤ D} {G : D ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (adj : F ⊣ G) {E M : C} {Q : D} (q : F.obj E ⟶ Q) (f : M ⟶ E) :
    f ≫ adj.homEquiv E Q q = 0 ↔ F.map f ≫ q = 0 := by
  rw [← adj.homEquiv_naturality_left]
  have hz : adj.homEquiv M Q 0 = 0 := by
    rw [Adjunction.homEquiv_unit, G.map_zero, comp_zero]
  rw [← hz, Equiv.apply_eq_iff_eq]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The OLD quotient sheaf on the OLD coefficient chart. -/
abbrev chartQuotientSheaf := pulledQuotientSheaf (J := J)
  (NaiveOrthogonal.globalRing (object k I J)) (object k I J).left.toSpecΓ

/-- The OLD universal quotient arrow, on its chart. -/
def chartGraphSheafProjection (b : Basis (I ⊕ J) k V) :
    chartCarrierSheaf (k := k) (V := V) (I := I) (J := J) ⟶
      chartQuotientSheaf (k := k) (I := I) (J := J) :=
  @pulledGraphSheafProjection k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance b (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ

/-- Every whole chart map lifts uniquely through the same old graph iff the quotient kills it. -/
theorem chartGraphSheaf_lift_iff (b : Basis (I ⊕ J) k V)
    (M : (object k I J).left.Modules)
    (f : M ⟶ chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :
    (∃! g : M ⟶ chartGraphSheaf (k := k) (I := I) (J := J),
      g ≫ chartGraphSheafInclusion b = f) ↔ f ≫ chartGraphSheafProjection b = 0 :=
  @pulledGraphSheaf_lift_iff k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ M f

/-- The OLD graph inclusion is the whole kernel on its chart. -/
def chartGraphSheafKernel (b : Basis (I ⊕ J) k V) :
    IsLimit (KernelFork.ofι (chartGraphSheafInclusion b)
      (show chartGraphSheafInclusion b ≫ chartGraphSheafProjection b = 0 from
        @pulledGraphSheaf_zero k V inferInstance inferInstance inferInstance I J
          inferInstance inferInstance inferInstance inferInstance b (NaiveOrthogonal.globalRing (object k I J)) inferInstance
          (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
          (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ)) :=
  @pulledGraphSheaf_kernel k V inferInstance inferInstance inferInstance I J
    inferInstance inferInstance inferInstance inferInstance b
    (NaiveOrthogonal.globalRing (object k I J)) inferInstance
    (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
    (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ

/-- The same tensor carrier on the same old all-basis glued Scheme, via its affinization. -/
abbrev atlasCarrierSheaf : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules :=
  let Z := basisGluedOver (k := k) (I := I) (J := J) (V := V)
  letI : Algebra k (NaiveOrthogonal.globalRing Z) := NaiveOrthogonal.globalAlgebra (A := k) Z
  pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing Z) Z.left.toSpecΓ

/-- Pulling the global carrier to each OLD chart has the exact OLD canonical comparison. -/
def atlasCarrierChartIso (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      chartCarrierSheaf (k := k) (V := V) (I := I) (J := J) :=
  canonicalCarrierSheafTestChangeIso (V := V) (basisGluedChartOver b)

/-- The chart test is the adjoint of the same carrier comparison followed by OLD quotient. -/
def atlasChartTest (b : Basis (I ⊕ J) k V) :
    atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) ⟶
      (Scheme.Modules.pushforward (basisGluedChart b)).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (basisGluedChart b)).homEquiv _ _
    ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b)

/-- All bases of the same old atlas contribute their whole quotient test. -/
def atlasAllChartTest :
    atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) ⟶
      ∏ᶜ (fun b : Basis (I ⊕ J) k V =>
        (Scheme.Modules.pushforward (basisGluedChart b)).obj
          (chartQuotientSheaf (k := k) (I := I) (J := J))) :=
  Pi.lift atlasChartTest

/-- A sheaf on the same glued graph Scheme: the kernel of all chart tests. -/
def atlasKernelSheaf : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules :=
  kernel (atlasAllChartTest (k := k) (V := V) (I := I) (J := J))

/-- Its inclusion is the exact kernel arrow into the same entire tensor carrier. -/
def atlasKernelInclusion : atlasKernelSheaf (k := k) (V := V) (I := I) (J := J) ⟶
    atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J) :=
  kernel.ι (atlasAllChartTest (k := k) (V := V) (I := I) (J := J))

/-- No local-flatness or kernel-pullback exactness premise is needed for the global Mono. -/
theorem atlasKernelInclusion_mono :
    Mono (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) :=
  inferInstanceAs (Mono (kernel.ι (atlasAllChartTest (k := k) (V := V) (I := I) (J := J))))

/-- The global kernel is killed by every individual whole chart test. -/
theorem atlasKernel_chart_zero (b : Basis (I ⊕ J) k V) :
    atlasKernelInclusion (k := k) (V := V) (I := I) (J := J) ≫ atlasChartTest b = 0 := by
  exact (wholeProduct_zero_iff atlasChartTest
    (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))).mp (kernel.condition _) b

/-- Every whole global module-sheaf map factors uniquely iff all chart tests kill it. -/
theorem atlasKernel_lift_iff
    (M : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules)
    (f : M ⟶ atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :
    (∃! g : M ⟶ atlasKernelSheaf (k := k) (V := V) (I := I) (J := J),
      g ≫ atlasKernelInclusion = f) ↔ ∀ b : Basis (I ⊕ J) k V, f ≫ atlasChartTest b = 0 :=
  (wholeKernel_lift_iff _ f).trans (wholeProduct_zero_iff _ f)

/-- EACH whole adjoint chart test vanishes exactly when the OLD local graph receives the map. -/
theorem atlasChartTest_lift_iff (b : Basis (I ⊕ J) k V)
    (M : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules)
    (f : M ⟶ atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :
    f ≫ atlasChartTest b = 0 ↔
      ∃! g : (Scheme.Modules.pullback (basisGluedChart b)).obj M ⟶
          chartGraphSheaf (k := k) (I := I) (J := J),
        g ≫ chartGraphSheafInclusion b =
          (Scheme.Modules.pullback (basisGluedChart b)).map f ≫ (atlasCarrierChartIso b).hom := by
  exact (wholeAdjoint_zero_iff
    (Scheme.Modules.pullbackPushforwardAdjunction (basisGluedChart b))
    ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b) f).trans
      ((by rw [Category.assoc] :
        (Scheme.Modules.pullback (basisGluedChart b)).map f ≫
            ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b) = 0 ↔
          ((Scheme.Modules.pullback (basisGluedChart b)).map f ≫
            (atlasCarrierChartIso b).hom) ≫ chartGraphSheafProjection b = 0).trans
        (chartGraphSheaf_lift_iff b _ _).symm)

/-- A global whole lift is equivalent to unique whole local lifts on every old basis chart. -/
theorem atlasKernel_local_lift_iff
    (M : (basisGlued (k := k) (I := I) (J := J) (V := V)).Modules)
    (f : M ⟶ atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :
    (∃! g : M ⟶ atlasKernelSheaf (k := k) (V := V) (I := I) (J := J),
      g ≫ atlasKernelInclusion = f) ↔
      ∀ b : Basis (I ⊕ J) k V,
        ∃! g : (Scheme.Modules.pullback (basisGluedChart b)).obj M ⟶
            chartGraphSheaf (k := k) (I := I) (J := J),
          g ≫ chartGraphSheafInclusion b =
            (Scheme.Modules.pullback (basisGluedChart b)).map f ≫ (atlasCarrierChartIso b).hom := by
  rw [atlasKernel_lift_iff]
  exact forall_congr' (fun b => atlasChartTest_lift_iff b M f)

/-- Each chart pullback of the global inclusion is killed by its OLD whole quotient. -/
theorem atlasKernel_chart_projection_zero (b : Basis (I ⊕ J) k V) :
    ((Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) ≫
      (atlasCarrierChartIso b).hom) ≫ chartGraphSheafProjection b = 0 := by
  have h := (wholeAdjoint_zero_iff
    (Scheme.Modules.pullbackPushforwardAdjunction (basisGluedChart b))
    ((atlasCarrierChartIso b).hom ≫ chartGraphSheafProjection b)
    (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))).mp
      (atlasKernel_chart_zero b)
  simpa only [Category.assoc] using h

/-- The old kernel limit supplies a canonical whole chart map from the global kernel. -/
def atlasKernelChartMap (b : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ⟶
      chartGraphSheaf (k := k) (I := I) (J := J) :=
  (KernelFork.IsLimit.lift' (chartGraphSheafKernel b)
    ((Scheme.Modules.pullback (basisGluedChart b)).map atlasKernelInclusion ≫
      (atlasCarrierChartIso b).hom) (atlasKernel_chart_projection_zero b)).val

/-- The canonical local map retains the whole carrier inclusion triangle. -/
theorem atlasKernelChartMap_inclusion (b : Basis (I ⊕ J) k V) :
    atlasKernelChartMap b ≫ chartGraphSheafInclusion b =
      (Scheme.Modules.pullback (basisGluedChart b)).map
        (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J)) ≫
          (atlasCarrierChartIso b).hom :=
  (KernelFork.IsLimit.lift' (chartGraphSheafKernel b) _
    (atlasKernel_chart_projection_zero b)).property

/-- Every other whole chart factor with the same carrier triangle is this exact map. -/
theorem atlasKernelChartMap_unique (b : Basis (I ⊕ J) k V)
    (g : (Scheme.Modules.pullback (basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)) ⟶
      chartGraphSheaf (k := k) (I := I) (J := J))
    (h : g ≫ chartGraphSheafInclusion b =
      (Scheme.Modules.pullback (basisGluedChart b)).map atlasKernelInclusion ≫
        (atlasCarrierChartIso b).hom) : g = atlasKernelChartMap b := by
  exact Fork.IsLimit.hom_ext (chartGraphSheafKernel b)
    (h.trans (atlasKernelChartMap_inclusion b).symm)

/-- Pullback along an open immersion preserves Monos via restriction. -/
theorem nativeOpenPullback_map_mono {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (i : M ⟶ N) [Mono i] : Mono ((Scheme.Modules.pullback f).map i) := by
  haveI : Mono ((Scheme.Modules.toPresheaf Y).map i) := inferInstance
  haveI : Mono ((Scheme.Modules.restrictFunctor f).map i) := by
    apply (Scheme.Modules.toPresheaf X).mono_of_mono_map
    haveI : ∀ U, Mono (((Scheme.Modules.toPresheaf X).map
        ((Scheme.Modules.restrictFunctor f).map i)).app U) := fun U => by
      change Mono (i.app (f ''ᵁ U.unop))
      exact inferInstanceAs (Mono (((Scheme.Modules.toPresheaf Y).map i).app
        (Opposite.op (f ''ᵁ U.unop))))
    exact NatTrans.mono_of_mono_app _
  exact mono_of_mono_fac ((Scheme.Modules.restrictFunctorIsoPullback f).inv.naturality i)


/-- The canonical whole chart comparison is a Mono; its surjectivity is a separate obligation. -/
theorem atlasKernelChartMap_mono (b : Basis (I ⊕ J) k V) : Mono (atlasKernelChartMap b) := by
  letI : IsOpenImmersion (basisGluedChart b) := basisGluedChart_open b
  letI := atlasKernelInclusion_mono (k := k) (V := V) (I := I) (J := J)
  letI := nativeOpenPullback_map_mono (basisGluedChart b)
    (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
  exact mono_of_mono_fac (atlasKernelChartMap_inclusion b)

end LocalDensityMass.SubspaceGraphChart
