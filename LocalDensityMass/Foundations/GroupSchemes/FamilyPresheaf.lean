import LocalDensityMass.Foundations.GroupSchemes.UniversalFamilyMembership

/-! Split-source/cokernel families modulo whole source AND quotient Isos. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Source, quotient, both whole maps, zero square, cokernel, and local frames.
No classifier or universal comparison is a field of this family object. -/
def SplitQuotientFamily (I : Type) (X : Over (NaiveOrthogonal.Base (A := k))) :=
  Σ (M Q : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
    (π : nativeFamilyCarrier (V := V) X ⟶ Q),
    PSigma fun hπ : i ≫ π = 0 =>
      { hc : IsColimit (CokernelCofork.ofπ π hπ) // HasAffineSplitFrames I X M i }

variable {X Y Z : Over (NaiveOrthogonal.Base (A := k))}

/-- The source object. -/
abbrev familySource (F : SplitQuotientFamily (V := V) I X) := F.1
/-- The quotient object. -/
abbrev familyQuotient (F : SplitQuotientFamily (V := V) I X) := F.2.1
/-- The whole inclusion into the same carrier. -/
abbrev familyInclusion (F : SplitQuotientFamily (V := V) I X) := F.2.2.1
/-- The whole quotient projection. -/
abbrev familyProjection (F : SplitQuotientFamily (V := V) I X) := F.2.2.2.1
/-- The supplied zero square. -/
theorem familyZero (F : SplitQuotientFamily (V := V) I X) :
    familyInclusion F ≫ familyProjection F = 0 := F.2.2.2.2.1
/-- The supplied IsColimit, not a classifier premise. -/
def familyIsCokernel (F : SplitQuotientFamily (V := V) I X) :
    IsColimit (CokernelCofork.ofπ (familyProjection F) (familyZero F)) := F.2.2.2.2.2.val
/-- The supplied precise local SOURCE-frame condition. -/
theorem familyFrames (F : SplitQuotientFamily (V := V) I X) :
    HasAffineSplitFrames I X (familySource F) (familyInclusion F) := F.2.2.2.2.2.property

/-- Whole equivalence retains source AND quotient Isos and both entire carrier triangles. -/
def FamilySame (F G : SplitQuotientFamily (V := V) I X) : Prop :=
  ∃ e : familySource F ≅ familySource G,
    e.hom ≫ familyInclusion G = familyInclusion F ∧
      ∃ d : familyQuotient F ≅ familyQuotient G,
        familyProjection F ≫ d.hom = familyProjection G

/-- Reflexivity uses identity whole source and quotient Isos. -/
theorem nativeFamilySame_refl (F : SplitQuotientFamily (V := V) I X) : FamilySame F F :=
  ⟨Iso.refl _, Category.id_comp _, Iso.refl _, Category.comp_id _⟩

/-- Symmetry retains the inverse whole source and quotient triangles. -/
theorem nativeFamilySame_symm (F G : SplitQuotientFamily (V := V) I X)
    (h : FamilySame F G) : FamilySame G F := by
  obtain ⟨e,he,d,hd⟩ := h
  refine ⟨e.symm,wholeIso_inverse_inclusion e _ _ he,d.symm,?_⟩
  rw [← hd, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- Transitivity composes whole source AND quotient comparisons. -/
theorem nativeFamilySame_trans (F G H : SplitQuotientFamily (V := V) I X)
    (h : FamilySame F G) (h' : FamilySame G H) : FamilySame F H := by
  obtain ⟨e,he,d,hd⟩ := h
  obtain ⟨e',he',d',hd'⟩ := h'
  refine ⟨e ≪≫ e',?_,d ≪≫ d',?_⟩
  · simp only [Iso.trans_hom, Category.assoc]; rw [he',he]
  · simp only [Iso.trans_hom, ← Category.assoc]; rw [hd,hd']

/-- Explicit equivalence relation; no global Setoid instance is introduced. -/
def nativeFamilySetoid : Setoid (SplitQuotientFamily (V := V) I X) where
  r := FamilySame
  iseqv := ⟨nativeFamilySame_refl,fun h => nativeFamilySame_symm _ _ h,
    fun h h' => nativeFamilySame_trans _ _ _ h h'⟩

/-- The family classes identify exactly whole source AND quotient comparisons. -/
def FamilyClass (I : Type) [Fintype I] [DecidableEq I] (X : Over (NaiveOrthogonal.Base (A := k))) :=
  Quotient (nativeFamilySetoid (k := k) (V := V) (I := I) (X := X))

/-- The same pulled universal source/quotient is a family object. -/
def nativeUniversalFamily (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    SplitQuotientFamily (V := V) I X :=
  ⟨nativeUniversalSource v,nativeUniversalQuotient v,nativeUniversalInclusion v,
    nativeUniversalProjection v,nativeUniversal_zero v,nativeUniversalIsCokernel v,
      nativeUniversal_hasAffineSplitFrames v⟩

variable (b : Basis (I ⊕ J) k V)

/-- The classifier is derived from local frames, not stored in the family. -/
def nativeFamilyClassifier (F : SplitQuotientFamily (V := V) I X) :
    X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J) :=
  (nativeFamily_existsUnique_classifyingMap (familySource F) (familyInclusion F) b
    (familyFrames F)).choose

/-- The derived classifier has the exact local whole source diagrams. -/
theorem nativeFamilyClassifier_presented (F : SplitQuotientFamily (V := V) I X) :
    LocallyPresented (nativeFamilyClassifier b F) (familySource F) (familyInclusion F) :=
  (nativeFamily_existsUnique_classifyingMap (familySource F) (familyInclusion F) b
    (familyFrames F)).choose_spec.1

/-- Whole family equivalence preserves the derived classifier. -/
theorem nativeFamilyClassifier_same (F G : SplitQuotientFamily (V := V) I X)
    (h : FamilySame F G) : nativeFamilyClassifier b F = nativeFamilyClassifier b G := by
  obtain ⟨e,he,d,hd⟩ := h
  exact nativeFamily_classifyingMap_unique _ _ _ _ (nativeFamilyClassifier_presented b F)
    (nativeLocallyPresented_iso_transport _ _ _ _ _ e he (nativeFamilyClassifier_presented b G))

/-- Both entire comparison Isos identify the family with its universal pullback. -/
theorem nativeFamily_same_universal (F : SplitQuotientFamily (V := V) I X) :
    FamilySame F (nativeUniversalFamily (nativeFamilyClassifier b F)) := by
  let v := nativeFamilyClassifier b F
  have hv := nativeFamilyClassifier_presented b F
  exact ⟨nativeGlobalSourceIso v _ _ hv,nativeGlobalSourceIso_hom_inclusion v _ _ hv,
    nativeGlobalQuotientIso v _ _ hv (familyProjection F) (familyZero F) (familyIsCokernel F),
    nativeGlobalQuotientIso_hom_projection v _ _ hv (familyProjection F) (familyZero F)
      (familyIsCokernel F)⟩

/-- Classifier equality characterizes exactly whole source AND quotient family equivalence. -/
theorem nativeFamilySame_iff_classifier (F G : SplitQuotientFamily (V := V) I X) :
    FamilySame F G ↔ nativeFamilyClassifier b F = nativeFamilyClassifier b G := by
  constructor
  · exact nativeFamilyClassifier_same b F G
  · intro h
    apply nativeFamilySame_trans F (nativeUniversalFamily (nativeFamilyClassifier b F)) G
      (nativeFamily_same_universal b F)
    rw [h]
    exact nativeFamilySame_symm _ _ (nativeFamily_same_universal b G)

/-- Universal families recover the Scheme map. -/
theorem nativeFamilyClassifier_universal
    (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    nativeFamilyClassifier b (nativeUniversalFamily v) = v :=
  nativeUniversal_classifier_unique v _ (nativeFamilyClassifier_presented b _)

/-- The source/quotient family classes correspond bijectively to maps to same old atlas. -/
def nativeFamilyClassEquiv : FamilyClass (V := V) I X ≃
    (X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) where
  toFun := Quotient.lift (nativeFamilyClassifier b) (fun F G h => nativeFamilyClassifier_same b F G h)
  invFun := fun v => Quotient.mk _ (nativeUniversalFamily v)
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ F => exact Quotient.sound (nativeFamilySame_symm _ _ (nativeFamily_same_universal b F))
  right_inv := nativeFamilyClassifier_universal b

/-- Scheme pullback of all family data; receiving cokernel and frames are PROVED. -/
def nativeFamilyPullback (f : Y ⟶ X) (F : SplitQuotientFamily (V := V) I X) :
    SplitQuotientFamily (V := V) I Y :=
  ⟨(Scheme.Modules.pullback f.left).obj (familySource F),
    (Scheme.Modules.pullback f.left).obj (familyQuotient F),
    nativeFamilyTestInclusion f (familySource F) (familyInclusion F),
    nativeFamilyTestProjection f (familyProjection F),
    nativeFamilyTest_zero f _ _ _ (familyZero F),
    nativeFamilyTestIsCokernel f _ _ _ (familyZero F) (familyIsCokernel F),
    hasAffineSplitFrames_test (familySource F) (familyInclusion F) b (familyFrames F) f⟩

/-- The derived classifier of the received family is the composite. -/
theorem nativeFamilyClassifier_pullback (f : Y ⟶ X)
    (F : SplitQuotientFamily (V := V) I X) :
    nativeFamilyClassifier b (nativeFamilyPullback b f F) = f ≫ nativeFamilyClassifier b F :=
  nativeFamily_classifyingMap_test_unique f _ _ _ (nativeFamilyClassifier_presented b F) _
    (nativeFamilyClassifier_presented b (nativeFamilyPullback b f F))

/-- Pullback respects whole source AND quotient equivalence. -/
theorem nativeFamilyPullback_same (f : Y ⟶ X)
    (F G : SplitQuotientFamily (V := V) I X) (h : FamilySame F G) :
    FamilySame (nativeFamilyPullback b f F) (nativeFamilyPullback b f G) := by
  obtain ⟨e,he,d,hd⟩ := h
  refine ⟨(Scheme.Modules.pullback f.left).mapIso e,
    wholeIso_normalized_source_triangle _ e _ _ he
      (canonicalCarrierSheafTestChangeIso (V := V) f),
    (Scheme.Modules.pullback f.left).mapIso d,?_⟩
  change ((canonicalCarrierSheafTestChangeIso (V := V) f).inv ≫
    (Scheme.Modules.pullback f.left).map (familyProjection F)) ≫
      (Scheme.Modules.pullback f.left).map d.hom =
        (canonicalCarrierSheafTestChangeIso (V := V) f).inv ≫
          (Scheme.Modules.pullback f.left).map (familyProjection G)
  rw [Category.assoc, ← (Scheme.Modules.pullback f.left).map_comp, hd]

/-- Pullback descends to the family classes through proved whole comparison triangles. -/
def nativeFamilyClassPullback (f : Y ⟶ X) :
    FamilyClass (V := V) I X → FamilyClass (V := V) I Y :=
  Quotient.map (nativeFamilyPullback b f) (fun {F G} h => nativeFamilyPullback_same b f F G h)

/-- Naturality is with the received family, not a classifier-defined replacement. -/
theorem nativeFamilyClassEquiv_pullback (f : Y ⟶ X) (q : FamilyClass (V := V) I X) :
    nativeFamilyClassEquiv b (nativeFamilyClassPullback b f q) =
      f ≫ nativeFamilyClassEquiv b q := by
  induction q using Quotient.ind with
  | _ F => exact nativeFamilyClassifier_pullback b f F

/-- Identity pullback is whole family equivalence before passing to classes. -/
theorem nativeFamilyPullback_id (F : SplitQuotientFamily (V := V) I X) :
    FamilySame (nativeFamilyPullback b (𝟙 X) F) F := by
  apply (nativeFamilySame_iff_classifier b _ _).mpr
  exact (nativeFamilyClassifier_pullback b (𝟙 X) F).trans (Category.id_comp _)

/-- Iterated pullback is whole family equivalence to direct composite pullback. -/
theorem nativeFamilyPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (F : SplitQuotientFamily (V := V) I X) :
    FamilySame (nativeFamilyPullback b g (nativeFamilyPullback b f F))
      (nativeFamilyPullback b (g ≫ f) F) := by
  apply (nativeFamilySame_iff_classifier b _ _).mpr
  rw [nativeFamilyClassifier_pullback, nativeFamilyClassifier_pullback,
    nativeFamilyClassifier_pullback, Category.assoc]

/-- The identity law holds for the quotient family pullback. -/
theorem nativeFamilyClassPullback_id (q : FamilyClass (V := V) I X) :
    nativeFamilyClassPullback b (𝟙 X) q = q := by
  apply (nativeFamilyClassEquiv b).injective
  rw [nativeFamilyClassEquiv_pullback, Category.id_comp]

/-- The composition law holds for the quotient family pullback. -/
theorem nativeFamilyClassPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (q : FamilyClass (V := V) I X) :
    nativeFamilyClassPullback b g (nativeFamilyClassPullback b f q) =
      nativeFamilyClassPullback b (g ≫ f) q := by
  apply (nativeFamilyClassEquiv b).injective
  rw [nativeFamilyClassEquiv_pullback, nativeFamilyClassEquiv_pullback,
    nativeFamilyClassEquiv_pullback, Category.assoc]

/-- The precise source/quotient family presheaf. -/
def nativeFamilyPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ Type (u+1) where
  obj X := FamilyClass (V := V) I X.unop
  map f := TypeCat.ofHom (nativeFamilyClassPullback b f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro q
    exact nativeFamilyClassPullback_id b q
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (nativeFamilyClassPullback_comp b g.unop f.unop q).symm

/-- The same old atlas representable presheaf, with only a universe lift on its Hom sets. -/
def nativeAtlasHomPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ Type (u+1) where
  obj X := ULift.{u+1} (X.unop ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
  map f := TypeCat.ofHom (fun v => ⟨f.unop ≫ v.down⟩)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro v
    exact congrArg ULift.up (Category.id_comp v.down)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    exact congrArg ULift.up (Category.assoc g.unop f.unop v.down)

/-- Natural representing equivalence for the precise explicit-source-frame/cokernel families. -/
def nativeFamilyRepresentingIso : nativeFamilyPresheaf b ≅
    nativeAtlasHomPresheaf (k := k) (V := V) (I := I) (J := J) :=
  NatIso.ofComponents (fun X =>
    { hom := TypeCat.ofHom (fun q => ⟨nativeFamilyClassEquiv b q⟩)
      inv := TypeCat.ofHom (fun v => (nativeFamilyClassEquiv b).symm v.down)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro q
        exact (nativeFamilyClassEquiv b).symm_apply_apply q
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro v
        exact congrArg ULift.up ((nativeFamilyClassEquiv b).apply_symm_apply v.down) })
    (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro q
      exact congrArg ULift.up (nativeFamilyClassEquiv_pullback b f.unop q))

end LocalDensityMass.SubspaceGraphChart
