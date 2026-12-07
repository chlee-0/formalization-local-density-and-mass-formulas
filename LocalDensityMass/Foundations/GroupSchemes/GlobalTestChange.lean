import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GlobalQuotientComparison

/-! Arbitrary Scheme tests of same global classifiers and whole universal comparisons. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TopologicalSpace
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- The entire base triangle is forced by the commuting Scheme square. -/
theorem whole_square_base {C : Type*} [Category C] {A B X Y S : C}
    (a : A ⟶ Y) (d : A ⟶ B) (f : Y ⟶ X) (j : B ⟶ X)
    (sy : Y ⟶ S) (sx : X ⟶ S) (sb : B ⟶ S)
    (hj : j ≫ sx = sb) (hf : f ≫ sx = sy) (h : a ≫ f = d ≫ j) :
    d ≫ sb = a ≫ sy := by
  rw [← hj, ← Category.assoc, ← h, Category.assoc, hf]

/-- Reorient the same whole canonical comparison without changing either map. -/
theorem wholeIso_comp_reorient {C : Type*} [Category C] {A B D E : C}
    (a : A ≅ B) (b : A ≅ D) (c : B ≅ E) (d : D ≅ E)
    (h : c = a.symm ≪≫ b ≪≫ d) : b ≪≫ d = a ≪≫ c := by
  rw [h]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

/-- Naturality and the whole carrier square retain the entire quotient projection. -/
theorem wholeIso_family_projection_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) (s : F ⋙ G ≅ H)
    {P Q : C} (p : P ⟶ Q) {T : D} {N : E}
    (a : F.obj P ≅ T) (b : G.obj T ≅ N) (c : H.obj P ≅ N)
    (h : G.map a.hom ≫ b.hom = (s.app P).hom ≫ c.hom) :
    b.inv ≫ G.map (a.inv ≫ F.map p) ≫ (s.app Q).hom = c.inv ≫ H.map p := by
  apply (cancel_epi ((G.mapIso a).hom ≫ b.hom)).mp
  have hn : G.map (F.map p) ≫ (s.app Q).hom = (s.app P).hom ≫ H.map p :=
    s.hom.naturality p
  simp only [Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc, G.map_comp]
  rw [← reassoc_of% G.map_comp a.hom a.inv, Iso.hom_inv_id, G.map_id,
    Category.id_comp, hn, reassoc_of% h, Iso.hom_inv_id_assoc]

/-- The quotient comparison maps through the entire receiving carrier inverse. -/
theorem wholeIso_quotient_test_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {E Q U : C} (p : E ⟶ Q) (r : E ⟶ U) (e : Q ≅ U)
    (h : p ≫ e.hom = r) {T S : D} (c : F.obj E ≅ T) (a : F.obj U ≅ S) :
    (c.inv ≫ F.map p) ≫ (F.mapIso e ≪≫ a).hom = (c.inv ≫ F.map r) ≫ a.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% F.map_comp p e.hom, h]

/-- The pullback composition has its whole object-level identity law. -/
theorem nativePullbackComp_unit {X Z : Scheme.{u}} (v : X ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 X) v).app N ≪≫
      (Scheme.Modules.pullbackCongr (Category.id_comp v)).app N =
        (Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback v).obj N) := by
  apply Iso.ext
  have h := congrArg (fun z => z.app N) (Scheme.Modules.pseudofunctor_right_unitality v)
  change ((Scheme.Modules.pullbackComp (𝟙 X) v).app N).inv ≫
    ((Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback v).obj N)).hom =
      ((Scheme.Modules.pullbackCongr (Category.id_comp v)).app N).hom at h
  exact (congrArg (fun z => ((Scheme.Modules.pullbackComp (𝟙 X) v).app N).hom ≫ z) h).symm.trans
    (by simp only [Iso.hom_inv_id_assoc])

/-- The object-level composition retains the Scheme associativity transport. -/
theorem nativePullbackComp_comp {W X Y Z : Scheme.{u}}
    (g : W ⟶ X) (f : X ⟶ Y) (v : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullbackComp f v).app N) ≪≫
      (Scheme.Modules.pullbackComp g (f ≫ v)).app N =
        (Scheme.Modules.pullbackComp g f).app ((Scheme.Modules.pullback v).obj N) ≪≫
          (Scheme.Modules.pullbackComp (g ≫ f) v).app N ≪≫
            (Scheme.Modules.pullbackCongr (Category.assoc g f v)).app N := by
  apply Iso.ext
  have h := congrArg (fun z => z.hom.app N) (pullbackComp_associativity_tail g f v)
  change (𝟙 _) ≫ _ = _ at h
  exact (Category.id_comp _).symm.trans h

/-- Whole natural Isos transport source or quotient comparison Isos. -/
theorem wholeIso_naturality {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (s : F ≅ G) {M N : C} (e : M ≅ N) :
    F.mapIso e ≪≫ s.app N = s.app M ≪≫ G.mapIso e := by
  apply Iso.ext
  exact s.hom.naturality e.hom

/-- Source/quotient comparison Isos have the whole identity law. -/
theorem nativePullbackIso_unit {X Z : Scheme.{u}} (v : X ⟶ Z) (N : Z.Modules)
    {M : X.Modules} (e : M ≅ (Scheme.Modules.pullback v).obj N) :
    (Scheme.Modules.pullback (𝟙 X)).mapIso e ≪≫
      (Scheme.Modules.pullbackComp (𝟙 X) v).app N ≪≫
        (Scheme.Modules.pullbackCongr (Category.id_comp v)).app N =
          (Scheme.Modules.pullbackId X).app M ≪≫ e := by
  rw [nativePullbackComp_unit]
  exact wholeIso_naturality (Scheme.Modules.pullbackId X) e

/-- Source/quotient comparison Isos compose through pullbackComp and Congr. -/
theorem nativePullbackIso_comp {W X Y Z : Scheme.{u}}
    (g : W ⟶ X) (f : X ⟶ Y) (v : Y ⟶ Z) (N : Z.Modules)
    {M : Y.Modules} (e : M ≅ (Scheme.Modules.pullback v).obj N) :
    (Scheme.Modules.pullback g).mapIso
      ((Scheme.Modules.pullback f).mapIso e ≪≫ (Scheme.Modules.pullbackComp f v).app N) ≪≫
        (Scheme.Modules.pullbackComp g (f ≫ v)).app N =
          (Scheme.Modules.pullbackComp g f).app M ≪≫
            (Scheme.Modules.pullback (g ≫ f)).mapIso e ≪≫
              (Scheme.Modules.pullbackComp (g ≫ f) v).app N ≪≫
                (Scheme.Modules.pullbackCongr (Category.assoc g f v)).app N := by
  have hn := wholeIso_naturality (Scheme.Modules.pullbackComp g f) e
  change (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullback f).mapIso e) ≪≫
    (Scheme.Modules.pullbackComp g f).app ((Scheme.Modules.pullback v).obj N) =
      (Scheme.Modules.pullbackComp g f).app M ≪≫
        (Scheme.Modules.pullback (g ≫ f)).mapIso e at hn
  simp only [Functor.mapIso_trans, Iso.trans_assoc]
  rw [nativePullbackComp_comp]
  rw [← Iso.trans_assoc _ ((Scheme.Modules.pullbackComp g f).app _), hn]
  simp only [Iso.trans_assoc]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X)

/-- The receiving family uses the same whole canonical tensor carrier. -/
def nativeFamilyTestInclusion (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X) :
    (Scheme.Modules.pullback f.left).obj M ⟶ nativeFamilyCarrier (V := V) Y :=
  (Scheme.Modules.pullback f.left).map i ≫ (canonicalCarrierSheafTestChangeIso (V := V) f).hom

/-- A receiving affine chart retains the entire normalized carrier composition. -/
theorem nativeFamilyTestCarrier_comp {S : Type u} [CommRing S] [Algebra k S]
    (a : NaiveOrthogonal.affineTest (A := k) S ⟶ Y) :
    (Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) f) ≪≫
      nativeAffineCarrierIso (V := V) a =
        (Scheme.Modules.pullbackComp a.left f.left).app (nativeFamilyCarrier (V := V) X) ≪≫
          nativeAffineCarrierIso (V := V) (a ≫ f) :=
  wholeIso_normalized_comp
    ((Scheme.Modules.pullbackComp a.left f.left).app (nativeFamilyCarrier (V := V) X))
    ((Scheme.Modules.pullback a.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) f))
    (canonicalCarrierSheafTestChangeIso (V := V) (a ≫ f))
    (canonicalCarrierSheafTestChangeIso (V := V) a)
    (affineReceivingCarrierIso (k := k) (V := V) S)
    (canonicalCarrierSheafTestChangeIso_comp (V := V) _ _ _ f a)

/-- Iterated affine restriction equals DIRECT restriction through pullbackComp. -/
theorem nativeAffineFamilyInclusion_test_comp (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := V) X)
    {S : Type u} [CommRing S] [Algebra k S]
    (a : NaiveOrthogonal.affineTest (A := k) S ⟶ Y) :
    nativeAffineFamilyInclusion a ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) =
        ((Scheme.Modules.pullbackComp a.left f.left).app M).hom ≫
          nativeAffineFamilyInclusion (a ≫ f) M i :=
  wholeIso_family_comp (Scheme.Modules.pullback f.left) (Scheme.Modules.pullback a.left)
    (Scheme.Modules.pullback (a.left ≫ f.left)) (Scheme.Modules.pullbackComp a.left f.left) i
    (canonicalCarrierSheafTestChangeIso (V := V) f) (nativeAffineCarrierIso (V := V) a)
    (nativeAffineCarrierIso (V := V) (a ≫ f))
    (congrArg Iso.hom (nativeFamilyTestCarrier_comp (V := V) f a))

/-- Pulling an affine open gives an affine open refinement around every receiving point. -/
theorem nativeAffineRefinement_of_test (R : CommAlgCat k)
    (j : NaiveOrthogonal.affineTest (A := k) R ⟶ X) (hj : IsOpenImmersion j.left)
    (y : Y.left) (hy : f.left y ∈ Set.range j.left) :
    ∃ (S : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) S ⟶ Y)
      (g : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R),
      IsOpenImmersion a.left ∧ y ∈ Set.range a.left ∧ a ≫ f = g ≫ j := by
  letI := hj
  have hrange : y ∈ Set.range (pullback.fst f.left j.left) := by
    rw [IsOpenImmersion.range_pullbackFst j.left f.left]
    exact hy
  obtain ⟨p,hp⟩ := hrange
  let U := (pullback f.left j.left).affineOpenCover
  let z := U.idx p
  obtain ⟨t,ht⟩ := U.covers p
  let aa := U.f z ≫ pullback.fst f.left j.left
  let gg := U.f z ≫ pullback.snd f.left j.left
  let α : k →+* U.X z := (Spec.preimage (aa ≫ Y.hom)).hom
  letI : Algebra k (U.X z) := α.toAlgebra
  let S : CommAlgCat k := CommAlgCat.of k (U.X z)
  let a : NaiveOrthogonal.affineTest (A := k) S ⟶ Y := Over.homMk aa (by
    exact (Spec.map_preimage (aa ≫ Y.hom)).symm)
  have hsquare : aa ≫ f.left = gg ≫ j.left := by
    dsimp [aa,gg]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  let g : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R :=
    Over.homMk gg ((whole_square_base aa gg f.left j.left Y.hom X.hom
      (NaiveOrthogonal.affineTest (A := k) R).hom j.w f.w hsquare).trans a.w)
  refine ⟨S,a,g,?_,?_,?_⟩
  · change IsOpenImmersion aa
    dsimp [aa]
    infer_instance
  · refine ⟨t,?_⟩
    change (pullback.fst f.left j.left) ((U.f z) t) = y
    rw [ht,hp]
  · apply Over.OverMorphism.ext
    exact hsquare

variable (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
  (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)

/-- Local source presentations survive every receiving Scheme test. -/
theorem nativeLocallyPresented_test (hv : LocallyPresented v M i) :
    LocallyPresented (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) := by
  intro y
  obtain ⟨R,j,hj,hy,b,q,hq,hfactor⟩ := hv (f.left y)
  obtain ⟨S,a,g,ha,hya,h⟩ := nativeAffineRefinement_of_test f R j hj y hy
  have hp := nativeAffinePresentation_comp j M i b q hq g
  have hd := nativeAffinePresentation_congr (g ≫ j) (a ≫ f) h.symm b M i (g ≫ q) hp
  refine ⟨S,a,ha,hya,b,g ≫ q,?_,?_⟩
  · exact affineUniversalPresentation_iso_transport S b _
      (nativeAffineFamilyInclusion a _ (nativeFamilyTestInclusion f M i)) _
      (nativeAffineFamilyInclusion (a ≫ f) M i)
      ((Scheme.Modules.pullbackComp a.left f.left).app M)
      (nativeAffineFamilyInclusion_test_comp f M i a).symm (g ≫ q) hd
  · calc
      a ≫ (f ≫ v) = (a ≫ f) ≫ v := (Category.assoc _ _ _).symm
      _ = (g ≫ j) ≫ v := congrArg (fun z => z ≫ v) h
      _ = (g ≫ q) ≫ basisGluedChartOver b := by rw [Category.assoc, hfactor, ← Category.assoc]

/-- Every receiving global locally-presented classifier is EXACTLY the composite map. -/
theorem nativeFamily_classifyingMap_test_unique (hv : LocallyPresented v M i)
    (w : Y ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hw : LocallyPresented w ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i)) : w = f ≫ v :=
  nativeFamily_classifyingMap_unique _ _ w (f ≫ v) hw (nativeLocallyPresented_test f v M i hv)

include v in
/-- No receiving classifier or frame is supplied: the composite is the UNIQUE receiving classifier. -/
theorem nativeFamily_classifyingMap_test_existsUnique (hv : LocallyPresented v M i) :
    ∃! w : Y ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J),
      LocallyPresented w ((Scheme.Modules.pullback f.left).obj M)
        (nativeFamilyTestInclusion f M i) :=
  ⟨f ≫ v,nativeLocallyPresented_test f v M i hv,
    fun w hw => nativeFamily_classifyingMap_test_unique f v M i hv w hw⟩

/-- The pullback composition comparison for the same universal source. -/
def nativeUniversalSourceTestIso :
    (Scheme.Modules.pullback f.left).obj (nativeUniversalSource v) ≅ nativeUniversalSource (f ≫ v) :=
  (Scheme.Modules.pullbackComp f.left v.left).app atlasKernelSheaf

/-- The pullback composition comparison for the same entire universal quotient. -/
def nativeUniversalQuotientTestIso :
    (Scheme.Modules.pullback f.left).obj (nativeUniversalQuotient v) ≅ nativeUniversalQuotient (f ≫ v) :=
  (Scheme.Modules.pullbackComp f.left v.left).app atlasQuotientSheaf

/-- Every Scheme test has the exact whole canonical carrier composition. -/
theorem nativeUniversalCarrier_test_comp :
    (Scheme.Modules.pullback f.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) v) ≪≫
      canonicalCarrierSheafTestChangeIso (V := V) f =
        (Scheme.Modules.pullbackComp f.left v.left).app atlasCarrierSheaf ≪≫
          canonicalCarrierSheafTestChangeIso (V := V) (f ≫ v) :=
  wholeIso_comp_reorient _ _ _ _ (canonicalCarrierSheafTestChangeIso_comp _ _ _ v f)

/-- The test Iso preserves the entire universal inclusion diagram. -/
theorem nativeUniversalSourceTestIso_inclusion :
    (nativeUniversalSourceTestIso f v).hom ≫ nativeUniversalInclusion (f ≫ v) =
      nativeFamilyTestInclusion f (nativeUniversalSource v) (nativeUniversalInclusion v) := by
  exact (wholeIso_family_comp (Scheme.Modules.pullback v.left) (Scheme.Modules.pullback f.left)
    (Scheme.Modules.pullback (f.left ≫ v.left)) (Scheme.Modules.pullbackComp f.left v.left)
    atlasKernelInclusion (canonicalCarrierSheafTestChangeIso (V := V) v)
    (canonicalCarrierSheafTestChangeIso (V := V) f)
    (canonicalCarrierSheafTestChangeIso (V := V) (f ≫ v))
    (congrArg Iso.hom (nativeUniversalCarrier_test_comp f v))).symm

/-- The same receiving Iso is exactly the mapped Iso followed by pullbackComp. -/
theorem nativeGlobalSourceIso_test (hv : LocallyPresented v M i) :
    nativeGlobalSourceIso (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) (nativeLocallyPresented_test f v M i hv) =
        (Scheme.Modules.pullback f.left).mapIso (nativeGlobalSourceIso v M i hv) ≪≫
          nativeUniversalSourceTestIso f v := by
  symm
  apply nativeGlobalSourceIso_unique
  exact wholeIso_family_test_triangle (Scheme.Modules.pullback f.left)
    (nativeGlobalSourceIso v M i hv) _ i (nativeGlobalSourceIso_hom_inclusion v M i hv)
    (nativeUniversalSourceTestIso f v) (canonicalCarrierSheafTestChangeIso (V := V) f) _
    (nativeUniversalSourceTestIso_inclusion f v).symm

variable {Q : X.left.Modules} (π : nativeFamilyCarrier (V := V) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- The quotient map is pulled through the same entire carrier inverse. -/
def nativeFamilyTestProjection : nativeFamilyCarrier (V := V) Y ⟶ (Scheme.Modules.pullback f.left).obj Q :=
  (canonicalCarrierSheafTestChangeIso (V := V) f).inv ≫ (Scheme.Modules.pullback f.left).map π

include hπ in
/-- The zero square transports through the whole carrier. -/
theorem nativeFamilyTest_zero :
    nativeFamilyTestInclusion f M i ≫ nativeFamilyTestProjection f π = 0 :=
  wholeIso_normalized_zero _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback f.left) i π hπ)
    (canonicalCarrierSheafTestChangeIso (V := V) f)

/-- Every receiving normalized projection has a cokernel, from the supplied hc. -/
def nativeFamilyTestIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ)) :=
  wholeCokernel_transport _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback f.left) i π hπ)
    (nativeFamilyCokernel_pullback M i π hπ hc f.left) (Iso.refl _)
    (canonicalCarrierSheafTestChangeIso (V := V) f) (nativeFamilyTestInclusion f M i)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl) (nativeFamilyTest_zero f M i π hπ)

/-- The exact whole universal quotient test square uses pullbackComp and same carrier. -/
theorem nativeUniversalQuotientTestIso_projection :
    nativeFamilyTestProjection f (nativeUniversalProjection v) ≫
      (nativeUniversalQuotientTestIso f v).hom = nativeUniversalProjection (f ≫ v) :=
  wholeIso_family_projection_comp (Scheme.Modules.pullback v.left) (Scheme.Modules.pullback f.left)
    (Scheme.Modules.pullback (f.left ≫ v.left)) (Scheme.Modules.pullbackComp f.left v.left)
    atlasQuotientProjection (canonicalCarrierSheafTestChangeIso (V := V) v)
    (canonicalCarrierSheafTestChangeIso (V := V) f)
    (canonicalCarrierSheafTestChangeIso (V := V) (f ≫ v))
    (congrArg Iso.hom (nativeUniversalCarrier_test_comp f v))

/-- The same receiving quotient Iso is exactly the mapped followed by pullbackComp. -/
theorem nativeGlobalQuotientIso_test (hv : LocallyPresented v M i) :
    nativeGlobalQuotientIso (f ≫ v) ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) (nativeLocallyPresented_test f v M i hv)
      (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ)
      (nativeFamilyTestIsCokernel f M i π hπ hc) =
        (Scheme.Modules.pullback f.left).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc) ≪≫
          nativeUniversalQuotientTestIso f v := by
  symm
  apply nativeGlobalQuotientIso_unique
  exact (wholeIso_quotient_test_triangle (Scheme.Modules.pullback f.left) π
    (nativeUniversalProjection v) (nativeGlobalQuotientIso v M i hv π hπ hc)
    (nativeGlobalQuotientIso_hom_projection v M i hv π hπ hc)
    (canonicalCarrierSheafTestChangeIso (V := V) f) (nativeUniversalQuotientTestIso f v)).trans
      (nativeUniversalQuotientTestIso_projection f v)

/-- Identity tests preserve the same global classifier. -/
theorem nativeFamily_classifyingMap_test_id (hv : LocallyPresented v M i)
    (w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hw : LocallyPresented w ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i)) : w = v :=
  (nativeFamily_classifyingMap_test_unique (𝟙 X) v M i hv w hw).trans (Category.id_comp v)

/-- Composite tests preserve the same classifier, including Scheme associativity. -/
theorem nativeFamily_classifyingMap_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := k))} (g : Z ⟶ Y)
    (w : Z ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hw : LocallyPresented w
      ((Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback f.left).obj M))
      (nativeFamilyTestInclusion g _ (nativeFamilyTestInclusion f M i))) : w = (g ≫ f) ≫ v :=
  (nativeFamily_classifyingMap_test_unique g (f ≫ v) _ _
    (nativeLocallyPresented_test f v M i hv) w hw).trans (Category.assoc g f v).symm

/-- The entire universal test comparison has the identity law, both maps. -/
theorem nativeUniversalSourceTestIso_id :
    nativeUniversalSourceTestIso (𝟙 X) v ≪≫
      (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasKernelSheaf =
        (Scheme.Modules.pullbackId X.left).app (nativeUniversalSource v) :=
  nativePullbackComp_unit v.left atlasKernelSheaf

/-- The entire universal quotient test comparison has the identity law, both maps. -/
theorem nativeUniversalQuotientTestIso_id :
    nativeUniversalQuotientTestIso (𝟙 X) v ≪≫
      (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasQuotientSheaf =
        (Scheme.Modules.pullbackId X.left).app (nativeUniversalQuotient v) :=
  nativePullbackComp_unit v.left atlasQuotientSheaf

/-- Whole universal test comparisons compose with the transport. -/
theorem nativeUniversalSourceTestIso_comp {Z : Over (NaiveOrthogonal.Base (A := k))} (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g.left).mapIso (nativeUniversalSourceTestIso f v) ≪≫
      nativeUniversalSourceTestIso g (f ≫ v) =
        (Scheme.Modules.pullbackComp g.left f.left).app (nativeUniversalSource v) ≪≫
          nativeUniversalSourceTestIso (g ≫ f) v ≪≫
            (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasKernelSheaf :=
  nativePullbackComp_comp g.left f.left v.left atlasKernelSheaf

/-- Whole universal quotient test comparisons compose with the same transport. -/
theorem nativeUniversalQuotientTestIso_comp {Z : Over (NaiveOrthogonal.Base (A := k))} (g : Z ⟶ Y) :
    (Scheme.Modules.pullback g.left).mapIso (nativeUniversalQuotientTestIso f v) ≪≫
      nativeUniversalQuotientTestIso g (f ≫ v) =
        (Scheme.Modules.pullbackComp g.left f.left).app (nativeUniversalQuotient v) ≪≫
          nativeUniversalQuotientTestIso (g ≫ f) v ≪≫
            (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasQuotientSheaf :=
  nativePullbackComp_comp g.left f.left v.left atlasQuotientSheaf

/-- The same chosen whole comparison satisfies the identity equation. -/
theorem nativeGlobalSourceIso_test_id (hv : LocallyPresented v M i) :
    nativeGlobalSourceIso ((𝟙 X) ≫ v) ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i) (nativeLocallyPresented_test (𝟙 X) v M i hv) ≪≫
        (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasKernelSheaf =
          (Scheme.Modules.pullbackId X.left).app M ≪≫ nativeGlobalSourceIso v M i hv := by
  exact (congrArg (fun e => e ≪≫
    (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasKernelSheaf)
    (nativeGlobalSourceIso_test (𝟙 X) v M i hv)).trans
      (nativePullbackIso_unit v.left atlasKernelSheaf (nativeGlobalSourceIso v M i hv))

/-- The same chosen whole quotient comparison satisfies the identity equation. -/
theorem nativeGlobalQuotientIso_test_id (hv : LocallyPresented v M i) :
    nativeGlobalQuotientIso ((𝟙 X) ≫ v) ((Scheme.Modules.pullback (𝟙 X.left)).obj M)
      (nativeFamilyTestInclusion (𝟙 X) M i) (nativeLocallyPresented_test (𝟙 X) v M i hv)
      (nativeFamilyTestProjection (𝟙 X) π) (nativeFamilyTest_zero (𝟙 X) M i π hπ)
      (nativeFamilyTestIsCokernel (𝟙 X) M i π hπ hc) ≪≫
        (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasQuotientSheaf =
          (Scheme.Modules.pullbackId X.left).app Q ≪≫ nativeGlobalQuotientIso v M i hv π hπ hc := by
  exact (congrArg (fun e => e ≪≫
    (Scheme.Modules.pullbackCongr (Category.id_comp v.left)).app atlasQuotientSheaf)
    (nativeGlobalQuotientIso_test (𝟙 X) v M i π hπ hc hv)).trans
      (nativePullbackIso_unit v.left atlasQuotientSheaf (nativeGlobalQuotientIso v M i hv π hπ hc))

/-- Chosen whole comparisons compose at the iterated receiving classifier. -/
theorem nativeGlobalSourceIso_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := k))} (g : Z ⟶ Y) :
    nativeGlobalSourceIso (g ≫ (f ≫ v))
      ((Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback f.left).obj M))
      (nativeFamilyTestInclusion g _ (nativeFamilyTestInclusion f M i))
      (nativeLocallyPresented_test g (f ≫ v) _ _ (nativeLocallyPresented_test f v M i hv)) =
        (Scheme.Modules.pullbackComp g.left f.left).app M ≪≫
          (Scheme.Modules.pullback (g.left ≫ f.left)).mapIso (nativeGlobalSourceIso v M i hv) ≪≫
            nativeUniversalSourceTestIso (g ≫ f) v ≪≫
              (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasKernelSheaf := by
  have h₁ := nativeGlobalSourceIso_test g (f ≫ v) _ _ (nativeLocallyPresented_test f v M i hv)
  have h₂ := congrArg (fun e => (Scheme.Modules.pullback g.left).mapIso e ≪≫
    nativeUniversalSourceTestIso g (f ≫ v)) (nativeGlobalSourceIso_test f v M i hv)
  exact h₁.trans (h₂.trans
    (nativePullbackIso_comp g.left f.left v.left atlasKernelSheaf (nativeGlobalSourceIso v M i hv)))

/-- Chosen whole quotient comparisons compose with the PROVED receiving cokernel. -/
theorem nativeGlobalQuotientIso_test_comp (hv : LocallyPresented v M i)
    {Z : Over (NaiveOrthogonal.Base (A := k))} (g : Z ⟶ Y) :
    let Mf := (Scheme.Modules.pullback f.left).obj M
    let if_ := nativeFamilyTestInclusion f M i
    let hfv := nativeLocallyPresented_test f v M i hv
    let πf := nativeFamilyTestProjection f π
    let hπf := nativeFamilyTest_zero f M i π hπ
    let hcf := nativeFamilyTestIsCokernel f M i π hπ hc
    nativeGlobalQuotientIso (g ≫ (f ≫ v)) ((Scheme.Modules.pullback g.left).obj Mf)
      (nativeFamilyTestInclusion g Mf if_) (nativeLocallyPresented_test g (f ≫ v) Mf if_ hfv)
      (nativeFamilyTestProjection g πf) (nativeFamilyTest_zero g Mf if_ πf hπf)
      (nativeFamilyTestIsCokernel g Mf if_ πf hπf hcf) =
        (Scheme.Modules.pullbackComp g.left f.left).app Q ≪≫
          (Scheme.Modules.pullback (g.left ≫ f.left)).mapIso (nativeGlobalQuotientIso v M i hv π hπ hc) ≪≫
            nativeUniversalQuotientTestIso (g ≫ f) v ≪≫
              (Scheme.Modules.pullbackCongr (Category.assoc g.left f.left v.left)).app atlasQuotientSheaf := by
  dsimp only
  have hfv := nativeLocallyPresented_test f v M i hv
  have h₁ := nativeGlobalQuotientIso_test g (f ≫ v) _ _
    (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ)
    (nativeFamilyTestIsCokernel f M i π hπ hc) hfv
  have h₂ := congrArg (fun e => (Scheme.Modules.pullback g.left).mapIso e ≪≫
    nativeUniversalQuotientTestIso g (f ≫ v)) (nativeGlobalQuotientIso_test f v M i π hπ hc hv)
  exact h₁.trans (h₂.trans
    (nativePullbackIso_comp g.left f.left v.left atlasQuotientSheaf
      (nativeGlobalQuotientIso v M i hv π hπ hc)))

end LocalDensityMass.SubspaceGraphChart
