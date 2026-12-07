import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineOverlapClassifiers

/-! Whole comparisons through the same carrier and open restrictions. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TopologicalSpace Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A natural functor Iso transports invertibility of a whole mapped morphism. -/
theorem wholeFunctor_map_isIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (a : F ≅ G) {M N : C} (f : M ⟶ N) [IsIso (G.map f)] :
    IsIso (F.map f) := by
  have h : F.map f = (a.app M).hom ≫ G.map f ≫ (a.app N).inv := by
    have hn := congrArg (fun z => z ≫ (a.app N).inv) (a.hom.naturality f)
    change (F.map f ≫ (a.app N).hom) ≫ (a.app N).inv =
      ((a.app M).hom ≫ G.map f) ≫ (a.app N).inv at hn
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hn
  rw [h]
  infer_instance

/-- The inverse of a whole comparison keeps its inclusion triangle. -/
theorem wholeIso_inverse_inclusion {C : Type*} [Category C] {M N E : C}
    (e : M ≅ N) (j : N ⟶ E) (i : M ⟶ E) (h : e.hom ≫ j = i) :
    e.inv ≫ i = j := by
  rw [← h, Iso.inv_hom_id_assoc]

/-- A natural Iso also reflects whole equality of mapped morphisms. -/
theorem wholeFunctor_map_eq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (a : F ≅ G) {M N : C} (f g : M ⟶ N) (h : G.map f = G.map g) :
    F.map f = F.map g := by
  apply (cancel_mono (a.app N).hom).mp
  change F.map f ≫ a.hom.app N = F.map g ≫ a.hom.app N
  rw [a.hom.naturality f, a.hom.naturality g, h]

/-- Whole graph presentations identify the same carrier subobject, with no pivot hypothesis. -/
theorem wholeIso_same_graph {C : Type*} [Category C]
    {M N G E D : C} (e : M ≅ G) (d : N ≅ G) (c : E ≅ D)
    (i : M ⟶ E) (j : N ⟶ E) (u : G ⟶ D) (r : D ⟶ G)
    (hr : u ≫ r = 𝟙 _)
    (he : e.hom ≫ u = i ≫ c.hom) (hd : d.hom ≫ u = j ≫ c.hom) :
    ∃ a : M ≅ N, a.hom ≫ j = i ∧ Mono j := by
  haveI : Mono u := mono_of_mono_fac hr
  have hj : Mono j := mono_of_mono_fac hd.symm
  refine ⟨e ≪≫ d.symm,?_,hj⟩
  apply (cancel_mono c.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hd, Iso.inv_hom_id_assoc, he]

/-- In a preserved pullback, equal whole subobjects give an invertible first projection. -/
theorem wholePullback_map_fst_isIso {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N E : C} (i : M ⟶ E) (j : N ⟶ E) [HasPullback i j]
    [PreservesLimit (cospan i j) F] [Mono (F.map j)]
    (e : F.obj M ≅ F.obj N) (he : e.hom ≫ F.map j = F.map i) :
    IsIso (F.map (pullback.fst i j)) := by
  have hp := (IsPullback.of_hasPullback i j).map F
  let s := hp.lift (𝟙 (F.obj M)) e.hom (by simpa only [Category.id_comp] using he.symm)
  have hs : s ≫ F.map (pullback.fst i j) = 𝟙 _ := hp.lift_fst _ _ _
  have ht : F.map (pullback.fst i j) ≫ e.hom = F.map (pullback.snd i j) := by
    apply (cancel_mono (F.map j)).mp
    rw [Category.assoc, he]
    exact hp.w
  have hh : F.map (pullback.fst i j) ≫ s = 𝟙 _ := by
    apply hp.hom_ext
    · rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hp.lift_snd, ht, Category.id_comp]
  exact ⟨⟨s,hh,hs⟩⟩

/-- The same pulled fibre product retains its invertible second projection. -/
theorem wholePullback_map_snd_isIso {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N E : C} (i : M ⟶ E) (j : N ⟶ E) [HasPullback i j]
    [PreservesLimit (cospan i j) F] [Mono (F.map j)]
    (e : F.obj M ≅ F.obj N) (he : e.hom ≫ F.map j = F.map i) :
    IsIso (F.map (pullback.snd i j)) := by
  haveI := wholePullback_map_fst_isIso F i j e he
  have ht : F.map (pullback.fst i j) ≫ e.hom = F.map (pullback.snd i j) := by
    apply (cancel_mono (F.map j)).mp
    rw [Category.assoc, he]
    exact (IsPullback.of_hasPullback i j).map F |>.w
  rw [← ht]
  infer_instance

/-- Retain exact right endpoint normalization of a four-factor whole Iso. -/
theorem wholeIso_assoc_normalization {C : Type*} [Category C] {A B D E F : C}
    (a : A ≅ B) (b : B ≅ D) (c : D ≅ E) (d : E ≅ F) :
    a ≪≫ b ≪≫ (c ≪≫ d) = (a ≪≫ b ≪≫ c) ≪≫ d := by
  simp only [Iso.trans_assoc]

/-- Composition coherence survives the same final receiving normalization. -/
theorem wholeIso_normalized_comp {C : Type*} [Category C] {A B D E F : C}
    (a : A ≅ B) (b : A ≅ D) (c : B ≅ E) (d : D ≅ E) (r : E ≅ F)
    (h : c = a.symm ≪≫ b ≪≫ d) :
    b ≪≫ (d ≪≫ r) = a ≪≫ (c ≪≫ r) := by
  rw [h]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

/-- Exact whole source and carrier congruence transports the full inclusion triangle. -/
theorem wholeIso_congr_source_triangle {C : Type*} [Category C]
    {A B D E F G : C} (a : A ≅ B) (b : B ≅ D) (c : E ≅ F)
    (d : F ≅ G) (r : E ≅ G) (u : B ⟶ E) (v : D ⟶ F) (i : A ⟶ G)
    (hn : u ≫ c.hom = b.hom ≫ v) (hc : c.hom ≫ d.hom = r.hom)
    (hi : a.hom ≫ u ≫ r.hom = i) :
    (a ≪≫ b).hom ≫ v ≫ d.hom = i := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [← reassoc_of% hn, hc, hi]

/-- Images of all opens in an open cover form a basis of the same base Scheme. -/
theorem nativeOpenCover_image_basis {X : Scheme.{u}} (U : X.OpenCover) :
    Opens.IsBasis (Set.range (fun p : Σ a : U.I₀, (U.X a).Opens => (U.f p.1) ''ᵁ p.2)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨a,y,hy⟩ := U.exists_eq x
  refine ⟨(U.f a) ''ᵁ ((U.f a) ⁻¹ᵁ W), ⟨⟨a,(U.f a) ⁻¹ᵁ W⟩,rfl⟩,?_,?_⟩
  · refine ⟨y,?_,hy⟩
    change U.f a y ∈ W
    rw [hy]
    exact hx
  · rintro z ⟨w,hw,rfl⟩
    exact hw

/-- Open pullbacks jointly detect isomorphisms on a Scheme cover. -/
theorem nativeOpenCover_isIso {X : Scheme.{u}} (U : X.OpenCover)
    {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ a, IsIso ((Scheme.Modules.pullback (U.f a)).map f)) : IsIso f := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let G : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let g : F ⟶ G := ⟨f.mapPresheaf⟩
  have hg : IsIso g := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (nativeOpenCover_image_basis U)
    intro p
    letI := hf p.1
    haveI : IsIso ((Scheme.Modules.restrictFunctor (U.f p.1)).map f) :=
      wholeFunctor_map_isIso (Scheme.Modules.restrictFunctorIsoPullback (U.f p.1)) f
    change IsIso (((Scheme.Modules.restrictFunctor (U.f p.1)).map f).app p.2)
    infer_instance
  letI := hg
  haveI : IsIso g.hom := (TopCat.Sheaf.forget Ab X).map_isIso g
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro W
  change IsIso (g.hom.app (op W))
  infer_instance

/-- Open restrictions jointly detect equality of whole module-sheaf arrows. -/
theorem nativeOpenCover_hom_ext {X : Scheme.{u}} (U : X.OpenCover)
    {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ a, (Scheme.Modules.pullback (U.f a)).map f =
      (Scheme.Modules.pullback (U.f a)).map g) : f = g := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext M.presheaf (F' := (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf Ab X))
    (nativeOpenCover_image_basis U)
  intro p
  have he := wholeFunctor_map_eq (Scheme.Modules.restrictFunctorIsoPullback (U.f p.1)) f g (h p.1)
  exact congrArg (fun z => z.app p.2) he

/-- Open restrictions detect monomorphisms, without an assumed global Mono. -/
theorem nativeOpenCover_mono {X : Scheme.{u}} (U : X.OpenCover)
    {M N : X.Modules} (j : M ⟶ N)
    (h : ∀ a, Mono ((Scheme.Modules.pullback (U.f a)).map j)) : Mono j := by
  constructor
  intro T f g hfg
  apply nativeOpenCover_hom_ext U
  intro a
  letI := h a
  apply (cancel_mono ((Scheme.Modules.pullback (U.f a)).map j)).mp
  simpa only [← Functor.map_comp] using congrArg (Scheme.Modules.pullback (U.f a)).map hfg

/-- Whole families locally isomorphic inside the same carrier are globally isomorphic. -/
theorem nativeOpenCover_sourceIso_exists {X : Scheme.{u}} (U : X.OpenCover)
    (M N E : X.Modules) (i : M ⟶ E) (j : N ⟶ E)
    (h : ∀ a, ∃ e : (Scheme.Modules.pullback (U.f a)).obj M ≅
        (Scheme.Modules.pullback (U.f a)).obj N,
      e.hom ≫ (Scheme.Modules.pullback (U.f a)).map j =
        (Scheme.Modules.pullback (U.f a)).map i ∧
          Mono ((Scheme.Modules.pullback (U.f a)).map j)) :
    ∃ e : M ≅ N, e.hom ≫ j = i := by
  have hfst : IsIso (pullback.fst i j) := by
    apply nativeOpenCover_isIso U
    intro a
    obtain ⟨e,he,hj⟩ := h a
    letI := hj
    letI := nativeOpenPullback_preservesLimits (U.f a)
    exact wholePullback_map_fst_isIso (Scheme.Modules.pullback (U.f a)) i j e he
  have hsnd : IsIso (pullback.snd i j) := by
    apply nativeOpenCover_isIso U
    intro a
    obtain ⟨e,he,hj⟩ := h a
    letI := hj
    letI := nativeOpenPullback_preservesLimits (U.f a)
    exact wholePullback_map_snd_isIso (Scheme.Modules.pullback (U.f a)) i j e he
  letI := hfst
  letI := hsnd
  refine ⟨(asIso (pullback.fst i j)).symm ≪≫ asIso (pullback.snd i j),?_⟩
  apply (cancel_epi (pullback.fst i j)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc]
  exact (pullback.condition (f := i) (g := j)).symm

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Over (NaiveOrthogonal.Base (A := k))}
  (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))

/-- The whole universal source on the base. -/
abbrev nativeUniversalSource := (Scheme.Modules.pullback v.left).obj
  (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J))

/-- The same universal inclusion through the OLD entire canonical carrier. -/
def nativeUniversalInclusion : nativeUniversalSource v ⟶ nativeFamilyCarrier (V := V) X :=
  (Scheme.Modules.pullback v.left).map atlasKernelInclusion ≫
    (canonicalCarrierSheafTestChangeIso (V := V) v).hom

variable {R : Type u} [CommRing R] [Algebra k R]
  (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X)
  (b : Basis (I ⊕ J) k V)
  (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)

/-- The OLD affine atlas carrier comparison IS the same normalized canonical comparison. -/
theorem affineAtlasCarrierIso_eq :
    affineAtlasCarrierIso R b q = nativeAffineCarrierIso (V := V) (q ≫ basisGluedChartOver b) := by
  exact (wholeIso_assoc_normalization
    ((Scheme.Modules.pullbackComp q.left (basisGluedChart b)).symm.app
      (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)))
    ((Scheme.Modules.pullback q.left).mapIso (atlasCarrierChartIso b))
    (canonicalCarrierSheafTestChangeIso (V := V) q)
    (affineReceivingCarrierIso (k := k) (V := V) R)).trans
      (congrArg (fun e => e ≪≫ affineReceivingCarrierIso (k := k) (V := V) R)
        (canonicalCarrierSheafTestChangeIso_comp (V := V) _ _ _ (basisGluedChartOver b) q)).symm

/-- Exact whole carrier composition for the global map and an affine test. -/
theorem nativeUniversalCarrier_comp :
    (Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) v) ≪≫
      nativeAffineCarrierIso (V := V) a =
        (Scheme.Modules.pullbackComp a.left v.left).app
          (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≪≫
            nativeAffineCarrierIso (V := V) (a ≫ v) := by
  exact wholeIso_normalized_comp
    ((Scheme.Modules.pullbackComp a.left v.left).app
      (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)))
    ((Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) v))
    (canonicalCarrierSheafTestChangeIso (V := V) (a ≫ v))
    (canonicalCarrierSheafTestChangeIso (V := V) a)
    (affineReceivingCarrierIso (k := k) (V := V) R)
    (canonicalCarrierSheafTestChangeIso_comp (V := V) _ _ _ v a)

/-- The normalized restriction of the global universal inclusion is its DIRECT composite. -/
theorem nativeUniversalInclusion_comp :
    nativeAffineFamilyInclusion a (nativeUniversalSource v) (nativeUniversalInclusion v) =
      ((Scheme.Modules.pullbackComp a.left v.left).app atlasKernelSheaf).hom ≫
        (Scheme.Modules.pullback (a ≫ v).left).map atlasKernelInclusion ≫
          (nativeAffineCarrierIso (V := V) (a ≫ v)).hom :=
  wholeIso_family_comp (Scheme.Modules.pullback v.left) (Scheme.Modules.pullback a.left)
    (Scheme.Modules.pullback (a.left ≫ v.left)) (Scheme.Modules.pullbackComp a.left v.left)
    atlasKernelInclusion (canonicalCarrierSheafTestChangeIso (V := V) v)
    (nativeAffineCarrierIso (V := V) a) (nativeAffineCarrierIso (V := V) (a ≫ v))
    (congrArg Iso.hom (nativeUniversalCarrier_comp v a))

/-- Every old-chart factorization gives a universal presentation of this restriction. -/
theorem nativeUniversalInclusion_presentation (h : a ≫ v = q ≫ basisGluedChartOver b) :
    AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj (nativeUniversalSource v))
      (nativeAffineFamilyInclusion a (nativeUniversalSource v) (nativeUniversalInclusion v)) q := by
  let e := (Scheme.Modules.pullbackCongr
    (congrArg (fun z : NaiveOrthogonal.affineTest (A := k) R ⟶
      basisGluedOver (k := k) (V := V) (I := I) (J := J) => z.left) h))
  refine ⟨(Scheme.Modules.pullbackComp a.left v.left).app atlasKernelSheaf ≪≫
    e.app atlasKernelSheaf, ?_⟩
  have hc := congrArg Iso.hom (nativeAffineCarrierIso_congr
    (V := V) (a ≫ v) (q ≫ basisGluedChartOver b) h)
  rw [← affineAtlasCarrierIso_eq b q] at hc
  have hn := e.hom.naturality (atlasKernelInclusion (k := k) (V := V) (I := I) (J := J))
  exact wholeIso_congr_source_triangle _ _ (e.app atlasCarrierSheaf)
    (affineAtlasCarrierIso R b q) (nativeAffineCarrierIso (V := V) (a ≫ v))
    _ _ _ hn hc (nativeUniversalInclusion_comp v a).symm

variable (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)

/-- The exact pointwise OLD-chart universal presentation property of the global map. -/
def LocallyPresented : Prop :=
  ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
    IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
      ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
        AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
          (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c

/-- Local presentations compare the whole restricted inclusions and prove Mono. -/
theorem nativeGlobalSource_local
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj M)
      (nativeAffineFamilyInclusion a M i) q)
    (h : a ≫ v = q ≫ basisGluedChartOver b) :
    ∃ e : (Scheme.Modules.pullback a.left).obj M ≅
        (Scheme.Modules.pullback a.left).obj (nativeUniversalSource v),
      e.hom ≫ (Scheme.Modules.pullback a.left).map (nativeUniversalInclusion v) =
        (Scheme.Modules.pullback a.left).map i ∧
          Mono ((Scheme.Modules.pullback a.left).map (nativeUniversalInclusion v)) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b _ _ q hq
  obtain ⟨d,hd⟩ := affineUniversalPresentation_graph R b _ _ q
    (nativeUniversalInclusion_presentation v a b q h)
  exact wholeIso_same_graph e d (nativeAffineCarrierIso (V := V) a)
    ((Scheme.Modules.pullback a.left).map i)
    ((Scheme.Modules.pullback a.left).map (nativeUniversalInclusion v))
    _ (graphSheafRetraction b R) (graphSheaf_retraction b R _) he hd

/-- Local OLD universal presentations give an entire global Iso and a PROVED global Mono. -/
theorem nativeGlobalSourceIso_exists (hv : LocallyPresented v M i) :
    ∃ e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i ∧
      Mono (nativeUniversalInclusion v) := by
  choose R a ha hx c q hq hfactor using hv
  have joint : ∀ x : X.left, ∃ z, ∃ y, (a z).left y = x := fun x => ⟨x,hx x⟩
  let U := nativeAffinePresentationCover X.left R a ha joint
  have hlocal := fun x => nativeGlobalSource_local v (a x) (c x) (q x) M i (hq x) (hfactor x)
  have hmono : Mono (nativeUniversalInclusion v) := by
    apply nativeOpenCover_mono U
    intro x
    exact (hlocal x).choose_spec.2
  obtain ⟨e,he⟩ := nativeOpenCover_sourceIso_exists U M (nativeUniversalSource v)
    (nativeFamilyCarrier (V := V) X) i (nativeUniversalInclusion v) hlocal
  exact ⟨e,he,hmono⟩

/-- The whole comparison, obtained without a frame or global Mono premise. -/
def nativeGlobalSourceIso (hv : LocallyPresented v M i) : M ≅ nativeUniversalSource v :=
  (nativeGlobalSourceIso_exists v M i hv).choose

/-- The entire global forward inclusion triangle through the same canonical carrier. -/
theorem nativeGlobalSourceIso_hom_inclusion (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).hom ≫ nativeUniversalInclusion v = i :=
  (nativeGlobalSourceIso_exists v M i hv).choose_spec.1

/-- The same inverse retains the entire global inclusion triangle. -/
theorem nativeGlobalSourceIso_inv_inclusion (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).inv ≫ i = nativeUniversalInclusion v := by
  exact wholeIso_inverse_inclusion (nativeGlobalSourceIso v M i hv) _ _
    (nativeGlobalSourceIso_hom_inclusion v M i hv)

/-- No alternative comparison Iso can have this whole global inclusion triangle. -/
theorem nativeGlobalSourceIso_unique (hv : LocallyPresented v M i)
    (e : M ≅ nativeUniversalSource v) (he : e.hom ≫ nativeUniversalInclusion v = i) :
    e = nativeGlobalSourceIso v M i hv := by
  letI := (nativeGlobalSourceIso_exists v M i hv).choose_spec.2
  apply Iso.ext
  apply (cancel_mono (nativeUniversalInclusion v)).mp
  exact he.trans (nativeGlobalSourceIso_hom_inclusion v M i hv).symm

/-- Existence and uniqueness retain the same entire global source diagram. -/
theorem nativeGlobalSourceIso_existsUnique (hv : LocallyPresented v M i) :
    ∃! e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i :=
  ⟨nativeGlobalSourceIso v M i hv, nativeGlobalSourceIso_hom_inclusion v M i hv,
    fun e he => nativeGlobalSourceIso_unique v M i hv e he⟩

/-- Every Scheme pullback retains the entire forward triangle. -/
theorem nativeGlobalSourceIso_pullback_hom {Y : Scheme.{u}} (f : Y ⟶ X.left)
    (hv : LocallyPresented v M i) :
    (Scheme.Modules.pullback f).map (nativeGlobalSourceIso v M i hv).hom ≫
      (Scheme.Modules.pullback f).map (nativeUniversalInclusion v) =
        (Scheme.Modules.pullback f).map i :=
  ((Scheme.Modules.pullback f).map_comp (nativeGlobalSourceIso v M i hv).hom
    (nativeUniversalInclusion v)).symm.trans
      (congrArg (Scheme.Modules.pullback f).map (nativeGlobalSourceIso_hom_inclusion v M i hv))

/-- Every Scheme pullback also retains the entire inverse triangle. -/
theorem nativeGlobalSourceIso_pullback_inv {Y : Scheme.{u}} (f : Y ⟶ X.left)
    (hv : LocallyPresented v M i) :
    (Scheme.Modules.pullback f).map (nativeGlobalSourceIso v M i hv).inv ≫
      (Scheme.Modules.pullback f).map i =
        (Scheme.Modules.pullback f).map (nativeUniversalInclusion v) :=
  ((Scheme.Modules.pullback f).map_comp (nativeGlobalSourceIso v M i hv).inv i).symm.trans
    (congrArg (Scheme.Modules.pullback f).map (nativeGlobalSourceIso_inv_inclusion v M i hv))

/-- The forward global diagram explicitly retains the entire OLD universal inclusion and carrier. -/
theorem nativeGlobalSourceIso_hom_inclusion_explicit (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).hom ≫
      (Scheme.Modules.pullback v.left).map atlasKernelInclusion ≫
        (canonicalCarrierSheafTestChangeIso (V := V) v).hom = i :=
  nativeGlobalSourceIso_hom_inclusion v M i hv

/-- The inverse global diagram explicitly retains the same whole carrier. -/
theorem nativeGlobalSourceIso_inv_inclusion_explicit (hv : LocallyPresented v M i) :
    (nativeGlobalSourceIso v M i hv).inv ≫ i =
      (Scheme.Modules.pullback v.left).map atlasKernelInclusion ≫
        (canonicalCarrierSheafTestChangeIso (V := V) v).hom :=
  nativeGlobalSourceIso_inv_inclusion v M i hv

include b in
/-- Under the exact local SOURCE-frame condition the same unique classifier has a UNIQUE entire Iso. -/
theorem nativeFamily_existsUnique_globalSource (hs : HasAffineSplitFrames I X M i) :
    ∃! w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J),
      LocallyPresented w M i ∧
        ∃! e : M ≅ nativeUniversalSource w, e.hom ≫ nativeUniversalInclusion w = i := by
  obtain ⟨w,hw,hunique⟩ := nativeFamily_existsUnique_classifyingMap M i b hs
  exact ⟨w,⟨hw,nativeGlobalSourceIso_existsUnique w M i hw⟩,
    fun z hz => hunique z hz.1⟩

end LocalDensityMass.SubspaceGraphChart
