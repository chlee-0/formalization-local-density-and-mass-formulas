import LocalDensityMass.Foundations.GroupSchemes.GlobalTestChange

/-! Membership of the same universal family in the precise source-frame class. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A whole Iso transports its entire inclusion through any normalized carrier. -/
theorem wholeIso_normalized_source_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N E : C} (e : M ≅ N) (i : M ⟶ E) (j : N ⟶ E)
    (he : e.hom ≫ j = i) {T : D} (c : F.obj E ≅ T) :
    (F.mapIso e).hom ≫ (F.map j ≫ c.hom) = F.map i ≫ c.hom := by
  simp only [Functor.mapIso_hom, ← Category.assoc, ← F.map_comp, he]

/-- An entire split graph diagram gives a retraction on its source. -/
theorem wholeIso_source_retraction {C : Type*} [Category C] {M G E : C}
    (e : M ≅ G) (i : M ⟶ E) (j : G ⟶ E) (r : E ⟶ G)
    (he : e.hom ≫ j = i) (hr : j ≫ r = 𝟙 G) :
    i ≫ (r ≫ e.inv) = 𝟙 M := by
  rw [← he, Category.assoc, ← Category.assoc j, hr, Category.id_comp, Iso.hom_inv_id]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Over (NaiveOrthogonal.Base (A := k))}
  (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))

/-- Every universal pullback has local OLD presentations, without a classifier premise. -/
theorem nativeUniversal_locallyPresented :
    LocallyPresented v (nativeUniversalSource v) (nativeUniversalInclusion v) := by
  intro x
  obtain ⟨b,y,hy⟩ := basisGluedChart_jointly_surjective (v.left x)
  obtain ⟨S,a,g,ha,hxa,h⟩ := nativeAffineRefinement_of_test v
    (CommAlgCat.of k (MvPolynomial (J × I) k)) (basisGluedChartOver b)
    (basisGluedChart_open b) x ⟨y,hy⟩
  exact ⟨S,a,ha,hxa,b,g,nativeUniversalInclusion_presentation v a b g h,h⟩

variable (M N : X.left.Modules)
  (i : M ⟶ nativeFamilyCarrier (V := V) X)
  (j : N ⟶ nativeFamilyCarrier (V := V) X)

/-- A global Iso transports the precise local whole presentation property. -/
theorem nativeLocallyPresented_iso_transport (e : M ≅ N) (he : e.hom ≫ j = i)
    (hv : LocallyPresented v N j) : LocallyPresented v M i := by
  intro x
  obtain ⟨R,a,ha,hxa,b,q,hq,hfactor⟩ := hv x
  refine ⟨R,a,ha,hxa,b,q,?_,hfactor⟩
  exact affineUniversalPresentation_iso_transport R b _ _ _ _
    ((Scheme.Modules.pullback a.left).mapIso e)
    (wholeIso_normalized_source_triangle (Scheme.Modules.pullback a.left) e i j he
      (nativeAffineCarrierIso (V := V) a)) q hq

omit N j in
/-- A local universal source diagram supplies affine frames and splitting. -/
theorem nativeLocallyPresented_hasAffineSplitFrames (hv : LocallyPresented v M i) :
    HasAffineSplitFrames I X M i := by
  intro x
  obtain ⟨R,a,ha,hxa,b,q,hq,hfactor⟩ := hv x
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b _ _ q hq
  exact ⟨R,a,ha,hxa,e,graphSheafRetraction b R ≫ e.inv,
    wholeIso_source_retraction e _ _ _ he (graphSheaf_retraction b R _)⟩

/-- Membership of every pulled universal source in the explicit affine split-frame class. -/
theorem nativeUniversal_hasAffineSplitFrames :
    HasAffineSplitFrames I X (nativeUniversalSource v) (nativeUniversalInclusion v) :=
  nativeLocallyPresented_hasAffineSplitFrames v _ _ (nativeUniversal_locallyPresented v)

omit N j in
/-- The precise local property is equivalent to an entire universal comparison. -/
theorem nativeLocallyPresented_iff_sourceIso :
    LocallyPresented v M i ↔
      ∃ e : M ≅ nativeUniversalSource v, e.hom ≫ nativeUniversalInclusion v = i := by
  constructor
  · intro hv
    exact ⟨nativeGlobalSourceIso v M i hv,nativeGlobalSourceIso_hom_inclusion v M i hv⟩
  · rintro ⟨e,he⟩
    exact nativeLocallyPresented_iso_transport v M _ i _ e he
      (nativeUniversal_locallyPresented v)

/-- The same universal pullback is classified by the map v. -/
theorem nativeUniversal_classifier_unique
    (w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hw : LocallyPresented w (nativeUniversalSource v) (nativeUniversalInclusion v)) : w = v :=
  nativeFamily_classifyingMap_unique _ _ w v hw (nativeUniversal_locallyPresented v)

/-- The chosen comparison of the universal family is the identity whole Iso. -/
theorem nativeUniversal_sourceIso_refl :
    nativeGlobalSourceIso v _ _ (nativeUniversal_locallyPresented v) = Iso.refl _ := by
  exact (nativeGlobalSourceIso_unique v _ _ (nativeUniversal_locallyPresented v)
    (Iso.refl _) (Category.id_comp _)).symm

/-- The universal inclusion is monic on every base, with no local-property premise. -/
theorem nativeUniversal_mono : Mono (nativeUniversalInclusion v) :=
  (nativeGlobalSourceIso_exists v _ _ (nativeUniversal_locallyPresented v)).choose_spec.2

/-- The chosen quotient comparison of the universal cokernel is the identity whole Iso. -/
theorem nativeUniversal_quotientIso_refl :
    nativeGlobalQuotientIso v _ _ (nativeUniversal_locallyPresented v)
      (nativeUniversalProjection v) (nativeUniversal_zero v) (nativeUniversalIsCokernel v) =
        Iso.refl _ := by
  exact (nativeGlobalQuotientIso_unique v _ _ (nativeUniversal_locallyPresented v)
    (nativeUniversalProjection v) (nativeUniversal_zero v) (nativeUniversalIsCokernel v)
    (Iso.refl _) (Category.comp_id _)).symm

/-- Entire isomorphic universal sources inside the same carrier force equality of maps. -/
theorem nativeUniversal_sourceIso_classifier
    (w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (e : nativeUniversalSource v ≅ nativeUniversalSource w)
    (he : e.hom ≫ nativeUniversalInclusion w = nativeUniversalInclusion v) : w = v :=
  nativeUniversal_classifier_unique v w
    ((nativeLocallyPresented_iff_sourceIso w _ _).mpr ⟨e,he⟩)

omit N j in
include I J in
/-- A universal comparison suffices for explicit affine frames, with no frame premise. -/
theorem nativeSourceIso_hasAffineSplitFrames (e : M ≅ nativeUniversalSource v)
    (he : e.hom ≫ nativeUniversalInclusion v = i) : HasAffineSplitFrames I X M i :=
  nativeLocallyPresented_hasAffineSplitFrames v M i
    ((nativeLocallyPresented_iff_sourceIso v M i).mpr ⟨e,he⟩)

variable (b : Basis (I ⊕ J) k V)

omit N j v in
include b in
/-- The exact local SOURCE-frame class is precisely the class of entire universal sources. -/
theorem hasAffineSplitFrames_iff_sourceIso :
    HasAffineSplitFrames I X M i ↔
      ∃ (w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
        (e : M ≅ nativeUniversalSource w), e.hom ≫ nativeUniversalInclusion w = i := by
  constructor
  · intro hs
    obtain ⟨w,hw,hu⟩ := nativeFamily_existsUnique_classifyingMap M i b hs
    exact ⟨w,nativeGlobalSourceIso w M i hw,nativeGlobalSourceIso_hom_inclusion w M i hw⟩
  · rintro ⟨w,e,he⟩
    exact nativeSourceIso_hasAffineSplitFrames w M i e he

omit N j v in
include b in
/-- The explicit local SOURCE-frame class survives every scheme test. -/
theorem hasAffineSplitFrames_test (hs : HasAffineSplitFrames I X M i)
    {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X) :
    HasAffineSplitFrames I Y ((Scheme.Modules.pullback f.left).obj M)
      (nativeFamilyTestInclusion f M i) := by
  obtain ⟨w,hw,hu⟩ := nativeFamily_existsUnique_classifyingMap M i b hs
  exact nativeLocallyPresented_hasAffineSplitFrames (f ≫ w) _ _
    (nativeLocallyPresented_test f w M i hw)

end LocalDensityMass.SubspaceGraphChart
