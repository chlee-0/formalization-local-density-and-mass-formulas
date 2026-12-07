import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineQuotientPivotCover

/-! Quotient-frame/Mono/cokernel families modulo whole source AND quotient Isos. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Source, quotient, both whole maps, zero square, cokernel, Mono and quotient frames.
No classifier or universal comparison is a field of this family object. -/
def FramedQuotientFamily (J : Type) (X : Over (NaiveOrthogonal.Base (A := k))) :=
  Σ (M Q : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
    (π : nativeFamilyCarrier (V := V) X ⟶ Q),
    PSigma fun hπ : i ≫ π = 0 =>
      { hc : IsColimit (CokernelCofork.ofπ π hπ) // Mono i ∧ HasAffineQuotientFrames J X Q π }

variable {X Y Z : Over (NaiveOrthogonal.Base (A := k))}

/-- The source object. -/
abbrev quotientFamilySource (F : FramedQuotientFamily (V := V) J X) := F.1
/-- The quotient object. -/
abbrev quotientFamilyQuotient (F : FramedQuotientFamily (V := V) J X) := F.2.1
/-- The whole inclusion into the same carrier. -/
abbrev quotientFamilyInclusion (F : FramedQuotientFamily (V := V) J X) := F.2.2.1
/-- The whole quotient projection. -/
abbrev quotientFamilyProjection (F : FramedQuotientFamily (V := V) J X) := F.2.2.2.1
/-- The supplied zero square. -/
theorem quotientFamilyZero (F : FramedQuotientFamily (V := V) J X) :
    quotientFamilyInclusion F ≫ quotientFamilyProjection F = 0 := F.2.2.2.2.1
/-- The supplied IsColimit, not a classifier premise. -/
def quotientFamilyIsCokernel (F : FramedQuotientFamily (V := V) J X) :
    IsColimit (CokernelCofork.ofπ (quotientFamilyProjection F) (quotientFamilyZero F)) := F.2.2.2.2.2.val
/-- The supplied Mono property of the inclusion. -/
theorem quotientFamilyMono (F : FramedQuotientFamily (V := V) J X) :
    Mono (quotientFamilyInclusion F) := F.2.2.2.2.2.property.1
/-- The supplied precise QUOTIENT frames and right sections. -/
theorem quotientFamilyFrames (F : FramedQuotientFamily (V := V) J X) :
    HasAffineQuotientFrames J X (quotientFamilyQuotient F) (quotientFamilyProjection F) :=
  F.2.2.2.2.2.property.2

/-- Whole equivalence retains source AND quotient Isos and both entire carrier triangles. -/
def QuotientFamilySame (F G : FramedQuotientFamily (V := V) J X) : Prop :=
  ∃ e : quotientFamilySource F ≅ quotientFamilySource G,
    e.hom ≫ quotientFamilyInclusion G = quotientFamilyInclusion F ∧
      ∃ d : quotientFamilyQuotient F ≅ quotientFamilyQuotient G,
        quotientFamilyProjection F ≫ d.hom = quotientFamilyProjection G

/-- Reflexivity uses identity whole source and quotient Isos. -/
theorem nativeQuotientFamilySame_refl (F : FramedQuotientFamily (V := V) J X) : QuotientFamilySame F F :=
  ⟨Iso.refl _, Category.id_comp _, Iso.refl _, Category.comp_id _⟩

/-- Symmetry retains the inverse whole source and quotient triangles. -/
theorem nativeQuotientFamilySame_symm (F G : FramedQuotientFamily (V := V) J X)
    (h : QuotientFamilySame F G) : QuotientFamilySame G F := by
  obtain ⟨e,he,d,hd⟩ := h
  refine ⟨e.symm,wholeIso_inverse_inclusion e _ _ he,d.symm,?_⟩
  rw [← hd, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- Transitivity composes whole source AND quotient comparisons. -/
theorem nativeQuotientFamilySame_trans (F G H : FramedQuotientFamily (V := V) J X)
    (h : QuotientFamilySame F G) (h' : QuotientFamilySame G H) : QuotientFamilySame F H := by
  obtain ⟨e,he,d,hd⟩ := h
  obtain ⟨e',he',d',hd'⟩ := h'
  refine ⟨e ≪≫ e',?_,d ≪≫ d',?_⟩
  · simp only [Iso.trans_hom, Category.assoc]; rw [he',he]
  · simp only [Iso.trans_hom, ← Category.assoc]; rw [hd,hd']

/-- Explicit equivalence relation; no global Setoid instance is introduced. -/
def nativeQuotientFamilySetoid : Setoid (FramedQuotientFamily (V := V) J X) where
  r := QuotientFamilySame
  iseqv := ⟨nativeQuotientFamilySame_refl,fun h => nativeQuotientFamilySame_symm _ _ h,
    fun h h' => nativeQuotientFamilySame_trans _ _ _ h h'⟩

/-- The family classes identify exactly whole source AND quotient comparisons. -/
def QuotientFamilyClass (J : Type) [Fintype J] [DecidableEq J] (X : Over (NaiveOrthogonal.Base (A := k))) :=
  Quotient (nativeQuotientFamilySetoid (k := k) (V := V) (J := J) (X := X))

/-- The same pulled universal source/quotient is a family object. -/
def nativeUniversalQuotientFamily (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    FramedQuotientFamily (V := V) J X :=
  ⟨nativeUniversalSource v,nativeUniversalQuotient v,nativeUniversalInclusion v,
    nativeUniversalProjection v,nativeUniversal_zero v,nativeUniversalIsCokernel v,
      ⟨nativeUniversal_mono v,nativeUniversal_hasAffineQuotientFrames v⟩⟩

variable (b : Basis (I ⊕ J) k V)

include b in
/-- Frames are derived from the Mono/cokernel and quotient frames. -/
theorem quotientFamilySourceFrames (F : FramedQuotientFamily (V := V) J X) :
    HasAffineSplitFrames I X (quotientFamilySource F) (quotientFamilyInclusion F) := by
  letI := quotientFamilyMono F
  exact hasAffineQuotientFrames_sourceFrames_of_mono _ _ _ (quotientFamilyZero F)
    (quotientFamilyIsCokernel F) b (quotientFamilyFrames F)

/-- Conversion retains the objects, both maps, zero and supplied cokernel. -/
def quotientFamilyAsSource (F : FramedQuotientFamily (V := V) J X) :
    SplitQuotientFamily (V := V) I X :=
  ⟨quotientFamilySource F,quotientFamilyQuotient F,quotientFamilyInclusion F,
    quotientFamilyProjection F,quotientFamilyZero F,quotientFamilyIsCokernel F,
    quotientFamilySourceFrames b F⟩

/-- The reverse conversion retains the same data and PROVES Mono and quotient frames. -/
def familyAsQuotient (F : SplitQuotientFamily (V := V) I X) :
    FramedQuotientFamily (V := V) J X :=
  ⟨familySource F,familyQuotient F,familyInclusion F,familyProjection F,familyZero F,
    familyIsCokernel F,⟨nativeGlobalFamily_mono _ _ _ (nativeFamilyClassifier_presented b F),
      nativeFamily_hasAffineQuotientFrames b F⟩⟩

/-- The classifier is derived through same-data frames, never stored. -/
def nativeQuotientFamilyClassifier (F : FramedQuotientFamily (V := V) J X) :
    X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J) :=
  nativeFamilyClassifier b (quotientFamilyAsSource b F)

/-- The derived classifier has the exact local whole source diagrams. -/
theorem nativeQuotientFamilyClassifier_presented (F : FramedQuotientFamily (V := V) J X) :
    LocallyPresented (nativeQuotientFamilyClassifier b F) (quotientFamilySource F) (quotientFamilyInclusion F) :=
  nativeFamilyClassifier_presented b (quotientFamilyAsSource b F)

/-- The inclusion is the whole kernel, derived from the stored data. -/
def quotientFamilyIsKernel (F : FramedQuotientFamily (V := V) J X) :
    IsLimit (KernelFork.ofι (quotientFamilyInclusion F) (quotientFamilyZero F)) :=
  nativeGlobalFamilyKernel _ _ _ (nativeQuotientFamilyClassifier_presented b F)
    (quotientFamilyProjection F) (quotientFamilyZero F) (quotientFamilyIsCokernel F)

/-- Whole family equivalence preserves the derived classifier. -/
theorem nativeQuotientFamilyClassifier_same (F G : FramedQuotientFamily (V := V) J X)
    (h : QuotientFamilySame F G) : nativeQuotientFamilyClassifier b F = nativeQuotientFamilyClassifier b G := by
  obtain ⟨e,he,d,hd⟩ := h
  exact nativeFamily_classifyingMap_unique _ _ _ _ (nativeQuotientFamilyClassifier_presented b F)
    (nativeLocallyPresented_iso_transport _ _ _ _ _ e he (nativeQuotientFamilyClassifier_presented b G))

/-- Both entire comparison Isos identify the family with its universal pullback. -/
theorem nativeQuotientFamily_same_universal (F : FramedQuotientFamily (V := V) J X) :
    QuotientFamilySame F (nativeUniversalQuotientFamily (nativeQuotientFamilyClassifier b F)) := by
  let v := nativeQuotientFamilyClassifier b F
  have hv := nativeQuotientFamilyClassifier_presented b F
  exact ⟨nativeGlobalSourceIso v _ _ hv,nativeGlobalSourceIso_hom_inclusion v _ _ hv,
    nativeGlobalQuotientIso v _ _ hv (quotientFamilyProjection F) (quotientFamilyZero F) (quotientFamilyIsCokernel F),
    nativeGlobalQuotientIso_hom_projection v _ _ hv (quotientFamilyProjection F) (quotientFamilyZero F)
      (quotientFamilyIsCokernel F)⟩

/-- Classifier equality characterizes exactly whole source AND quotient family equivalence. -/
theorem nativeQuotientFamilySame_iff_classifier (F G : FramedQuotientFamily (V := V) J X) :
    QuotientFamilySame F G ↔ nativeQuotientFamilyClassifier b F = nativeQuotientFamilyClassifier b G := by
  constructor
  · exact nativeQuotientFamilyClassifier_same b F G
  · intro h
    apply nativeQuotientFamilySame_trans F (nativeUniversalQuotientFamily (nativeQuotientFamilyClassifier b F)) G
      (nativeQuotientFamily_same_universal b F)
    rw [h]
    exact nativeQuotientFamilySame_symm _ _ (nativeQuotientFamily_same_universal b G)

/-- Universal families recover the Scheme map. -/
theorem nativeQuotientFamilyClassifier_universal
    (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    nativeQuotientFamilyClassifier b (nativeUniversalQuotientFamily v) = v :=
  nativeUniversal_classifier_unique v _ (nativeQuotientFamilyClassifier_presented b _)

/-- The source/quotient family classes correspond bijectively to maps to same old atlas. -/
def nativeQuotientFamilyClassEquiv : QuotientFamilyClass (V := V) J X ≃
    (X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) where
  toFun := Quotient.lift (nativeQuotientFamilyClassifier b) (fun F G h => nativeQuotientFamilyClassifier_same b F G h)
  invFun := fun v => Quotient.mk _ (nativeUniversalQuotientFamily v)
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ F => exact Quotient.sound (nativeQuotientFamilySame_symm _ _ (nativeQuotientFamily_same_universal b F))
  right_inv := nativeQuotientFamilyClassifier_universal b

/-- Scheme pullback of all family data; receiving cokernel and frames are PROVED. -/
def nativeQuotientFamilyPullback (f : Y ⟶ X) (F : FramedQuotientFamily (V := V) J X) :
    FramedQuotientFamily (V := V) J Y :=
  familyAsQuotient b (nativeFamilyPullback b f (quotientFamilyAsSource b F))

/-- The derived classifier of the received family is the composite. -/
theorem nativeQuotientFamilyClassifier_pullback (f : Y ⟶ X)
    (F : FramedQuotientFamily (V := V) J X) :
    nativeQuotientFamilyClassifier b (nativeQuotientFamilyPullback b f F) = f ≫ nativeQuotientFamilyClassifier b F :=
  nativeFamily_classifyingMap_test_unique f _ _ _ (nativeQuotientFamilyClassifier_presented b F) _
    (nativeQuotientFamilyClassifier_presented b (nativeQuotientFamilyPullback b f F))

/-- Pullback respects whole source AND quotient equivalence. -/
theorem nativeQuotientFamilyPullback_same (f : Y ⟶ X)
    (F G : FramedQuotientFamily (V := V) J X) (h : QuotientFamilySame F G) :
    QuotientFamilySame (nativeQuotientFamilyPullback b f F) (nativeQuotientFamilyPullback b f G) := by
  obtain ⟨e,he,d,hd⟩ := h
  refine ⟨(Scheme.Modules.pullback f.left).mapIso e,
    wholeIso_normalized_source_triangle _ e _ _ he
      (canonicalCarrierSheafTestChangeIso (V := V) f),
    (Scheme.Modules.pullback f.left).mapIso d,?_⟩
  change ((canonicalCarrierSheafTestChangeIso (V := V) f).inv ≫
    (Scheme.Modules.pullback f.left).map (quotientFamilyProjection F)) ≫
      (Scheme.Modules.pullback f.left).map d.hom =
        (canonicalCarrierSheafTestChangeIso (V := V) f).inv ≫
          (Scheme.Modules.pullback f.left).map (quotientFamilyProjection G)
  rw [Category.assoc, ← (Scheme.Modules.pullback f.left).map_comp, hd]

/-- Pullback descends to the family classes through proved whole comparison triangles. -/
def nativeQuotientFamilyClassPullback (f : Y ⟶ X) :
    QuotientFamilyClass (V := V) J X → QuotientFamilyClass (V := V) J Y :=
  Quotient.map (nativeQuotientFamilyPullback b f) (fun {F G} h => nativeQuotientFamilyPullback_same b f F G h)

/-- Naturality is with the received family, not a classifier-defined replacement. -/
theorem nativeQuotientFamilyClassEquiv_pullback (f : Y ⟶ X) (q : QuotientFamilyClass (V := V) J X) :
    nativeQuotientFamilyClassEquiv b (nativeQuotientFamilyClassPullback b f q) =
      f ≫ nativeQuotientFamilyClassEquiv b q := by
  induction q using Quotient.ind with
  | _ F => exact nativeQuotientFamilyClassifier_pullback b f F

/-- Identity pullback is whole family equivalence before passing to classes. -/
theorem nativeQuotientFamilyPullback_id (F : FramedQuotientFamily (V := V) J X) :
    QuotientFamilySame (nativeQuotientFamilyPullback b (𝟙 X) F) F := by
  apply (nativeQuotientFamilySame_iff_classifier b _ _).mpr
  exact (nativeQuotientFamilyClassifier_pullback b (𝟙 X) F).trans (Category.id_comp _)

/-- Iterated pullback is whole family equivalence to direct composite pullback. -/
theorem nativeQuotientFamilyPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (F : FramedQuotientFamily (V := V) J X) :
    QuotientFamilySame (nativeQuotientFamilyPullback b g (nativeQuotientFamilyPullback b f F))
      (nativeQuotientFamilyPullback b (g ≫ f) F) := by
  apply (nativeQuotientFamilySame_iff_classifier b _ _).mpr
  rw [nativeQuotientFamilyClassifier_pullback, nativeQuotientFamilyClassifier_pullback,
    nativeQuotientFamilyClassifier_pullback, Category.assoc]

/-- The identity law holds for the quotient family pullback. -/
theorem nativeQuotientFamilyClassPullback_id (q : QuotientFamilyClass (V := V) J X) :
    nativeQuotientFamilyClassPullback b (𝟙 X) q = q := by
  apply (nativeQuotientFamilyClassEquiv b).injective
  rw [nativeQuotientFamilyClassEquiv_pullback, Category.id_comp]

/-- The composition law holds for the quotient family pullback. -/
theorem nativeQuotientFamilyClassPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (q : QuotientFamilyClass (V := V) J X) :
    nativeQuotientFamilyClassPullback b g (nativeQuotientFamilyClassPullback b f q) =
      nativeQuotientFamilyClassPullback b (g ≫ f) q := by
  apply (nativeQuotientFamilyClassEquiv b).injective
  rw [nativeQuotientFamilyClassEquiv_pullback, nativeQuotientFamilyClassEquiv_pullback,
    nativeQuotientFamilyClassEquiv_pullback, Category.assoc]

/-- The precise source/quotient family presheaf. -/
def nativeQuotientFamilyPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ Type (u+1) where
  obj X := QuotientFamilyClass (V := V) J X.unop
  map f := TypeCat.ofHom (nativeQuotientFamilyClassPullback b f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro q
    exact nativeQuotientFamilyClassPullback_id b q
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (nativeQuotientFamilyClassPullback_comp b g.unop f.unop q).symm

/-- Natural representing equivalence for the precise quotient-frame/Mono/cokernel families. -/
def nativeQuotientFamilyRepresentingIso : nativeQuotientFamilyPresheaf b ≅
    nativeAtlasHomPresheaf (k := k) (V := V) (I := I) (J := J) :=
  NatIso.ofComponents (fun X =>
    { hom := TypeCat.ofHom (fun q => ⟨nativeQuotientFamilyClassEquiv b q⟩)
      inv := TypeCat.ofHom (fun v => (nativeQuotientFamilyClassEquiv b).symm v.down)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro q
        exact (nativeQuotientFamilyClassEquiv b).symm_apply_apply q
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro v
        exact congrArg ULift.up ((nativeQuotientFamilyClassEquiv b).apply_symm_apply v.down) })
    (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro q
      exact congrArg ULift.up (nativeQuotientFamilyClassEquiv_pullback b f.unop q))

/-- The quotient-data round trip has identity whole source AND quotient Isos. -/
theorem quotientFamilyAsSource_roundtrip (F : FramedQuotientFamily (V := V) J X) :
    QuotientFamilySame (familyAsQuotient b (quotientFamilyAsSource b F)) F := by
  change ∃ e : quotientFamilySource F ≅ quotientFamilySource F,
    e.hom ≫ quotientFamilyInclusion F = quotientFamilyInclusion F ∧
      ∃ d : quotientFamilyQuotient F ≅ quotientFamilyQuotient F,
        quotientFamilyProjection F ≫ d.hom = quotientFamilyProjection F
  exact ⟨Iso.refl _,Category.id_comp _,Iso.refl _,Category.comp_id _⟩

/-- The source-data round trip has identity whole source AND quotient Isos. -/
theorem familyAsQuotient_roundtrip (F : SplitQuotientFamily (V := V) I X) :
    FamilySame (quotientFamilyAsSource b (familyAsQuotient b F)) F := by
  change ∃ e : familySource F ≅ familySource F,
    e.hom ≫ familyInclusion F = familyInclusion F ∧
      ∃ d : familyQuotient F ≅ familyQuotient F,
        familyProjection F ≫ d.hom = familyProjection F
  exact ⟨Iso.refl _,Category.id_comp _,Iso.refl _,Category.comp_id _⟩

/-- Same-data conversions give an equivalence of the two family classes. -/
def nativeQuotientSourceClassEquiv : QuotientFamilyClass (V := V) J X ≃
    FamilyClass (V := V) I X where
  toFun := Quotient.map (quotientFamilyAsSource b) (fun {_ _} h => h)
  invFun := Quotient.map (familyAsQuotient b) (fun {_ _} h => h)
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ F => exact Quotient.sound (quotientFamilyAsSource_roundtrip b F)
  right_inv := by
    intro q
    induction q using Quotient.ind with
    | _ F => exact Quotient.sound (familyAsQuotient_roundtrip b F)

/-- Same-data conversion commutes with pullback through whole identity Isos. -/
theorem nativeQuotientSourceClassEquiv_pullback (f : Y ⟶ X)
    (q : QuotientFamilyClass (V := V) J X) :
    nativeQuotientSourceClassEquiv b (nativeQuotientFamilyClassPullback b f q) =
      nativeFamilyClassPullback b f (nativeQuotientSourceClassEquiv b q) := by
  induction q using Quotient.ind with
  | _ F =>
    exact Quotient.sound
      (show FamilySame
        (quotientFamilyAsSource b (nativeQuotientFamilyPullback b f F))
        (nativeFamilyPullback b f (quotientFamilyAsSource b F)) from
        ⟨Iso.refl ((Scheme.Modules.pullback f.left).obj (quotientFamilySource F)),
          Category.id_comp _,
          Iso.refl ((Scheme.Modules.pullback f.left).obj (quotientFamilyQuotient F)),
          Category.comp_id _⟩)

/-- Natural same-data comparison with the existing source-family presheaf. -/
def nativeQuotientSourcePresheafIso : nativeQuotientFamilyPresheaf b ≅ nativeFamilyPresheaf b :=
  NatIso.ofComponents (fun X =>
    { hom := TypeCat.ofHom (nativeQuotientSourceClassEquiv b)
      inv := TypeCat.ofHom (nativeQuotientSourceClassEquiv b).symm
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro q
        exact (nativeQuotientSourceClassEquiv b).symm_apply_apply q
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro q
        exact (nativeQuotientSourceClassEquiv b).apply_symm_apply q })
    (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro q
      exact nativeQuotientSourceClassEquiv_pullback b f.unop q)

end LocalDensityMass.SubspaceGraphChart
