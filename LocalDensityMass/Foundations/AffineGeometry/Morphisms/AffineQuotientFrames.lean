import LocalDensityMass.Foundations.GroupSchemes.FamilyPresheaf

/-! Affine quotient frames and splittings from the supplied cokernel. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Transport a section through the entire quotient comparison. -/
theorem wholeIso_quotient_section {C : Type*} [Category C] {E Q T : C}
    (d : Q ≅ T) (p : E ⟶ Q) (q : E ⟶ T) (s : T ⟶ E)
    (hd : p ≫ d.hom = q) (hs : s ≫ q = 𝟙 T) :
    (d.hom ≫ s) ≫ p = 𝟙 Q := by
  have h : q ≫ d.inv = p := by rw [← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h, Category.assoc, ← Category.assoc s, hs, Category.id_comp, Iso.hom_inv_id]

/-- Functorial quotient comparisons through a whole normalized carrier. -/
theorem wholeFunctor_quotient_triangle {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {E Q T : C} {E' : D} (c : F.obj E ≅ E')
    (p : E ⟶ Q) (q : E ⟶ T) (d : Q ≅ T) (hd : p ≫ d.hom = q) :
    (c.inv ≫ F.map p) ≫ (F.mapIso d).hom = c.inv ≫ F.map q := by
  rw [Functor.mapIso_hom, Category.assoc, ← F.map_comp, hd]

/-- Transport a right section along a whole quotient Iso. -/
theorem wholeIso_quotient_section_transport {C : Type*} [Category C] {E Q T : C}
    (d : Q ≅ T) (p : E ⟶ Q) (q : E ⟶ T) (s : Q ⟶ E)
    (hd : p ≫ d.hom = q) (hs : s ≫ p = 𝟙 Q) :
    (d.inv ≫ s) ≫ q = 𝟙 T := by
  rw [← hd, Category.assoc, ← Category.assoc s, hs, Category.id_comp, Iso.inv_hom_id]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Over (NaiveOrthogonal.Base (A := k))}
  {R : CommAlgCat k} (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X)
  (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
  {Q : X.left.Modules} (π : nativeFamilyCarrier (V := V) X ⟶ Q)
  (hπ : i ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- The direct affine quotient map uses the same old entire affine carrier. -/
def nativeAffineFamilyProjection : carrierSheaf (k := k) (V := V) R ⟶
    (Scheme.Modules.pullback a.left).obj Q :=
  (nativeAffineCarrierIso (V := V) a).inv ≫ (Scheme.Modules.pullback a.left).map π

include hπ in
/-- Zero square after direct affine restriction and whole carrier normalization. -/
theorem nativeAffineFamily_zero :
    nativeAffineFamilyInclusion a M i ≫ nativeAffineFamilyProjection a π = 0 :=
  wholeIso_normalized_zero _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback a.left) i π hπ)
    (nativeAffineCarrierIso (V := V) a)

/-- The supplied cokernel is preserved and normalized to the OLD affine carrier. -/
def nativeAffineFamilyIsCokernel :
    IsColimit (CokernelCofork.ofπ (nativeAffineFamilyProjection a π)
      (nativeAffineFamily_zero a M i π hπ)) :=
  wholeCokernel_transport _ _
    (wholeFunctor_map_zero_square (Scheme.Modules.pullback a.left) i π hπ)
    (nativeFamilyCokernel_pullback M i π hπ hc a.left) (Iso.refl _)
    (nativeAffineCarrierIso (V := V) a) (nativeAffineFamilyInclusion a M i)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
    (nativeAffineFamily_zero a M i π hπ)

/-- Precise local QUOTIENT frames with right splittings. No source is stored. -/
def HasAffineQuotientFrames (J : Type) (X : Over (NaiveOrthogonal.Base (A := k)))
    (Q : X.left.Modules) (π : nativeFamilyCarrier (V := V) X ⟶ Q) : Prop :=
  ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
    IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
      ∃ d : (Scheme.Modules.pullback a.left).obj Q ≅ quotientSheaf (J := J) R,
        ∃ s : (Scheme.Modules.pullback a.left).obj Q ⟶ carrierSheaf (k := k) (V := V) R,
          s ≫ nativeAffineFamilyProjection a π = 𝟙 _

omit M i hπ hc in
/-- A whole quotient Iso preserves the direct affine projection triangle. -/
theorem nativeAffineFamilyProjection_iso {Q' : X.left.Modules}
    (π' : nativeFamilyCarrier (V := V) X ⟶ Q') (d : Q ≅ Q') (hd : π ≫ d.hom = π') :
    nativeAffineFamilyProjection a π ≫ ((Scheme.Modules.pullback a.left).mapIso d).hom =
      nativeAffineFamilyProjection a π' :=
  wholeFunctor_quotient_triangle (Scheme.Modules.pullback a.left)
    (nativeAffineCarrierIso (V := V) a) π π' d hd

omit a M i hπ hc in
/-- QUOTIENT frames and sections transport through an entire quotient Iso. -/
theorem hasAffineQuotientFrames_iso_transport {Q' : X.left.Modules}
    (π' : nativeFamilyCarrier (V := V) X ⟶ Q') (d : Q ≅ Q') (hd : π ≫ d.hom = π')
    (h : HasAffineQuotientFrames J X Q π) : HasAffineQuotientFrames J X Q' π' := by
  intro x
  obtain ⟨R,a,ha,hxa,e,s,hs⟩ := h x
  let da := (Scheme.Modules.pullback a.left).mapIso d
  exact ⟨R,a,ha,hxa,da.symm ≪≫ e,da.inv ≫ s,
    wholeIso_quotient_section_transport da _ _ _
      (nativeAffineFamilyProjection_iso a π π' d hd) hs⟩

variable (b : Basis (I ⊕ J) k V)
  (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
  (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj M)
    (nativeAffineFamilyInclusion a M i) q)

include hπ hc hq in
/-- A local whole source presentation produces the entire quotient frame and section. -/
theorem nativeAffinePresentation_quotientFrame :
    ∃ (A : Matrix J I R) (d : (Scheme.Modules.pullback a.left).obj Q ≅ quotientSheaf (J := J) R),
      nativeAffineFamilyProjection a π ≫ d.hom = graphSheafProjection b R A ∧
      (d.hom ≫ graphSheafSection b R) ≫ nativeAffineFamilyProjection a π = 𝟙 _ := by
  letI := affineUniversalPresentation_pivot R b _ _ q hq
  let d := affineFamilyQuotientIso b R _ _ (nativeAffineFamilyProjection a π)
    (nativeAffineFamily_zero a M i π hπ) (nativeAffineFamilyIsCokernel a M i π hπ hc)
  have hd := affineFamilyQuotientIso_hom_projection b R _ _ (nativeAffineFamilyProjection a π)
    (nativeAffineFamily_zero a M i π hπ) (nativeAffineFamilyIsCokernel a M i π hπ hc)
  exact ⟨affineFamilyMatrix b R _ _,d,hd,wholeIso_quotient_section d _ _ _ hd (graphSheaf_section b R _)⟩

omit a b q hq in
include hπ hc in
/-- Local presentation of the source plus EXPLICIT cokernel gives quotient frames. -/
theorem nativeLocallyPresented_hasAffineQuotientFrames
    (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hv : LocallyPresented v M i) : HasAffineQuotientFrames J X Q π := by
  intro x
  obtain ⟨R,a,ha,hxa,b,q,hq,hfactor⟩ := hv x
  obtain ⟨A,d,hd,hs⟩ := nativeAffinePresentation_quotientFrame a M i π hπ hc b q hq
  exact ⟨R,a,ha,hxa,d,d.hom ≫ graphSheafSection b R,hs⟩

omit a q hq in
include b hπ hc in
/-- Precise frames imply QUOTIENT frames, retaining the cokernel. -/
theorem hasAffineSplitFrames_quotientFrames (hs : HasAffineSplitFrames I X M i) :
    HasAffineQuotientFrames J X Q π := by
  obtain ⟨v,hv,hu⟩ := nativeFamily_existsUnique_classifyingMap M i b hs
  exact nativeLocallyPresented_hasAffineQuotientFrames M i π hπ hc v hv

omit a b q hq M i π hπ hc in
/-- Every universal quotient has affine frames and right splittings. -/
theorem nativeUniversal_hasAffineQuotientFrames
    (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    HasAffineQuotientFrames J X (nativeUniversalQuotient v) (nativeUniversalProjection v) :=
  nativeLocallyPresented_hasAffineQuotientFrames _ _ _ (nativeUniversal_zero v)
    (nativeUniversalIsCokernel v) v (nativeUniversal_locallyPresented v)

omit a q hq in
include b hπ hc in
/-- Every Scheme test has quotient frames; receiving exactness is proved. -/
theorem hasAffineSplitFrames_test_quotientFrames (hs : HasAffineSplitFrames I X M i)
    (f : Y ⟶ X) :
    HasAffineQuotientFrames J Y ((Scheme.Modules.pullback f.left).obj Q)
      (nativeFamilyTestProjection f π) :=
  hasAffineSplitFrames_quotientFrames _ _ _ (nativeFamilyTest_zero f M i π hπ)
    (nativeFamilyTestIsCokernel f M i π hπ hc) b
    (hasAffineSplitFrames_test M i b hs f)

omit a M i π hπ hc q hq in
include b in
/-- Family DATA has quotient frames, with no extra frame or exactness premise. -/
theorem nativeFamily_hasAffineQuotientFrames (F : SplitQuotientFamily (V := V) I X) :
    HasAffineQuotientFrames J X (familyQuotient F) (familyProjection F) :=
  hasAffineSplitFrames_quotientFrames _ _ _ (familyZero F) (familyIsCokernel F) b (familyFrames F)

omit a M i π hπ hc q hq in
include b in
/-- The pulled family DATA has receiving quotient frames on every Scheme test. -/
theorem nativeFamilyPullback_hasAffineQuotientFrames (f : Y ⟶ X)
    (F : SplitQuotientFamily (V := V) I X) :
    HasAffineQuotientFrames J Y (familyQuotient (nativeFamilyPullback b f F))
      (familyProjection (nativeFamilyPullback b f F)) :=
  nativeFamily_hasAffineQuotientFrames b (nativeFamilyPullback b f F)

omit a q hq in
include b hc in
/-- The SOURCE class and supplied cokernel prove the whole kernel. -/
def hasAffineSplitFrames_kernel (hs : HasAffineSplitFrames I X M i) :
    IsLimit (KernelFork.ofι i hπ) := by
  let v := (nativeFamily_existsUnique_classifyingMap M i b hs).choose
  have hv := (nativeFamily_existsUnique_classifyingMap M i b hs).choose_spec.1
  exact nativeGlobalFamilyKernel v M i hv π hπ hc

omit a q hq in
include b hc in
/-- Whole kernel exactness on every test for this SOURCE class. No general kernel preservation. -/
def hasAffineSplitFrames_test_kernel (hs : HasAffineSplitFrames I X M i) (f : Y ⟶ X) :
    IsLimit (KernelFork.ofι (nativeFamilyTestInclusion f M i) (nativeFamilyTest_zero f M i π hπ)) :=
  hasAffineSplitFrames_kernel _ _ _ (nativeFamilyTest_zero f M i π hπ)
    (nativeFamilyTestIsCokernel f M i π hπ hc) b (hasAffineSplitFrames_test M i b hs f)

omit a M i π hπ hc q hq in
include b in
/-- Whole family equivalence preserves quotient frames through its quotient comparison. -/
theorem nativeFamilySame_quotientFrames (F G : SplitQuotientFamily (V := V) I X)
    (h : FamilySame F G) : HasAffineQuotientFrames J X (familyQuotient G) (familyProjection G) := by
  obtain ⟨e,he,d,hd⟩ := h
  exact hasAffineQuotientFrames_iso_transport (familyProjection F) (familyProjection G) d hd
    (nativeFamily_hasAffineQuotientFrames b F)

end LocalDensityMass.SubspaceGraphChart
