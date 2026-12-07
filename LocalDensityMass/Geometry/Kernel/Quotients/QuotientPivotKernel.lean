import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineQuotientFrames

/-! The local quotient-pivot converse for an EXPLICIT whole kernel. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

section Whole
variable {C : Type*} [Category C] [Preadditive C]
  {G E T Q M : C} (j : G ⟶ E) (r : E ⟶ G) (q : E ⟶ T) (s : T ⟶ E)
  (p : E ⟶ Q) [IsIso (s ≫ p)]

/-- The kernel graph after normalizing the invertible quotient coordinate block. -/
def wholeQuotientPivotInclusion : G ⟶ E := j - j ≫ p ≫ inv (s ≫ p) ≫ s

/-- The normalized quotient retains the whole coordinate section. -/
theorem wholeQuotientPivot_section : s ≫ (p ≫ inv (s ≫ p)) = 𝟙 T := by
  rw [← Category.assoc, IsIso.hom_inv_id]

include j in
/-- The recovered graph is killed by the entire quotient map. -/
theorem wholeQuotientPivot_zero : wholeQuotientPivotInclusion j s p ≫ p = 0 := by
  simp only [wholeQuotientPivotInclusion, Preadditive.sub_comp, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, sub_self]

/-- The recovered graph has the same old left-coordinate retraction. -/
theorem wholeQuotientPivot_retraction (hj : j ≫ r = 𝟙 G) (hsr : s ≫ r = 0) :
    wholeQuotientPivotInclusion j s p ≫ r = 𝟙 G := by
  simp only [wholeQuotientPivotInclusion, Preadditive.sub_comp, Category.assoc, hsr,
    comp_zero, sub_zero, hj]

/-- The entire carrier splits using the recovered kernel and normalized quotient. -/
theorem wholeQuotientPivot_split (h : r ≫ j + q ≫ s = 𝟙 E) :
    r ≫ wholeQuotientPivotInclusion j s p + p ≫ (inv (s ≫ p) ≫ s) = 𝟙 E := by
  have hsps : s ≫ p ≫ inv (s ≫ p) ≫ s = s := by
    rw [← Category.assoc s p, IsIso.hom_inv_id_assoc]
  have hh := congrArg (fun z => z ≫ (p ≫ inv (s ≫ p)) ≫ s) h
  simp only [Preadditive.add_comp, Category.assoc, hsps, Category.id_comp] at hh
  calc
    _ = r ≫ j - r ≫ j ≫ p ≫ inv (s ≫ p) ≫ s + p ≫ inv (s ≫ p) ≫ s := by
      simp only [wholeQuotientPivotInclusion, Preadditive.comp_sub, Category.assoc]
    _ = r ≫ j - r ≫ j ≫ p ≫ inv (s ≫ p) ≫ s +
        (r ≫ j ≫ p ≫ inv (s ≫ p) ≫ s + q ≫ s) :=
      congrArg (fun z => r ≫ j - r ≫ j ≫ p ≫ inv (s ≫ p) ≫ s + z) hh.symm
    _ = r ≫ j + q ≫ s := by abel
    _ = 𝟙 E := h

/-- Whole kernel exactness for the recovered graph, without a source-frame hypothesis. -/
def wholeQuotientPivot_isKernel (hj : j ≫ r = 𝟙 G) (hsr : s ≫ r = 0)
    (h : r ≫ j + q ≫ s = 𝟙 E) :
    IsLimit (KernelFork.ofι (wholeQuotientPivotInclusion j s p) (wholeQuotientPivot_zero j s p)) :=
  wholeSplitKernel_isLimit _ r p (inv (s ≫ p) ≫ s)
    (wholeQuotientPivot_retraction j r s p hj hsr)
    (wholeQuotientPivot_zero j s p) (wholeQuotientPivot_split j r q s p h)

variable (i : M ⟶ E) (hi : i ≫ p = 0) (hk : IsLimit (KernelFork.ofι i hi))
  (hj : j ≫ r = 𝟙 G) (hsr : s ≫ r = 0) (h : r ≫ j + q ≫ s = 𝟙 E)

/-- The supplied whole kernel is compared with the recovered graph by uniqueness. -/
def wholeQuotientPivotSourceIso : M ≅ G :=
  hk.conePointUniqueUpToIso (wholeQuotientPivot_isKernel j r q s p hj hsr h)

/-- The forward entire triangle retains the supplied inclusion. -/
theorem wholeQuotientPivotSourceIso_inclusion :
    (wholeQuotientPivotSourceIso j r q s p i hi hk hj hsr h).hom ≫
      wholeQuotientPivotInclusion j s p = i :=
  IsLimit.conePointUniqueUpToIso_hom_comp hk
    (wholeQuotientPivot_isKernel j r q s p hj hsr h) WalkingParallelPair.zero

/-- The whole comparison is exactly the left-coordinate pivot. -/
theorem wholeQuotientPivotSourceIso_hom :
    (wholeQuotientPivotSourceIso j r q s p i hi hk hj hsr h).hom = i ≫ r := by
  have he := congrArg (fun z => z ≫ r)
    (wholeQuotientPivotSourceIso_inclusion j r q s p i hi hk hj hsr h)
  simpa only [Category.assoc, wholeQuotientPivot_retraction j r s p hj hsr, Category.comp_id] using he

include hk hj hsr h in
/-- The quotient block pivot and EXPLICIT kernel force the source block pivot invertible. -/
theorem wholeQuotientPivot_source_isIso : IsIso (i ≫ r) := by
  rw [← wholeQuotientPivotSourceIso_hom j r q s p i hi hk hj hsr h]
  infer_instance
/-- A whole quotient frame and section identity force the quotient coordinate block Iso. -/
theorem wholeIso_quotientBlock_isIso {C : Type*} [Category C] {E Q T : C}
    (d : Q ≅ T) (s : T ⟶ E) (p : E ⟶ Q) (h : (d.hom ≫ s) ≫ p = 𝟙 Q) :
    IsIso (s ≫ p) := by
  have hu : s ≫ p = d.inv := by
    have hh := congrArg (fun z => d.inv ≫ z) h
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id] using hh
  rw [hu]
  infer_instance
end Whole

/-- A whole retraction and supplied cokernel give the whole kernel. -/
def wholeRetraction_isKernel {C : Type*} [Category C] [Abelian C] {M E Q : C}
    (i : M ⟶ E) (r : E ⟶ M) (hr : i ≫ r = 𝟙 M) (p : E ⟶ Q)
    (hp : i ≫ p = 0) (hc : IsColimit (CokernelCofork.ofπ p hp)) :
    IsLimit (KernelFork.ofι i hp) := by
  haveI : Mono i := mono_of_mono_fac hr
  exact Abelian.monoIsKernelOfCokernel _ hc

variable {k V R : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [Algebra k R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (b : Basis (I ⊕ J) k V)

/-- The OLD right-coordinate section has zero left coordinate, including empty blocks. -/
theorem graphSheafSection_retraction : graphSheafSection b R ≫ graphSheafRetraction b R = 0 := by
  have h : ModuleCat.ofHom (scalarComplement b R) ≫ ModuleCat.ofHom (scalarRetraction b R) =
      (0 : ModuleCat.of R (J → R) ⟶ ModuleCat.of R (I → R)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext t
    change (b.baseChange R).equivFun
      ((b.baseChange R).equivFun.symm (Sum.elim 0 x)) (Sum.inl t) = 0
    rw [LinearEquiv.apply_symm_apply]
    rfl
  exact ((tilde.functor (CommRingCat.of R)).map_comp _ _).symm.trans
    ((congrArg (tilde.functor (CommRingCat.of R)).map h).trans tilde.map_zero)

variable (R : Type u) [CommRing R] [Algebra k R]
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)
  {Q : (Spec (CommRingCat.of R)).Modules} (π : carrierSheaf (k := k) (V := V) R ⟶ Q)
  (hπ : i ≫ π = 0) (hk : IsLimit (KernelFork.ofι i hπ))
  [IsIso (graphSheafSection b R ≫ π)]

include hk in
/-- A quotient pivot and whole kernel imply the old source pivot. -/
theorem affineQuotientPivot_source_isIso : IsIso (i ≫ graphSheafRetraction b R) :=
  wholeQuotientPivot_source_isIso (graphSheafInclusion b R (0 : Matrix J I R))
    (graphSheafRetraction b R) (graphSheafProjection b R (0 : Matrix J I R))
    (graphSheafSection b R) π i hπ hk (graphSheaf_retraction b R 0)
    (graphSheafSection_retraction b) (graphSheaf_split b R 0)

include hk in
/-- The kernel source gets an entire graph frame, both triangles and a retraction. -/
theorem affineQuotientPivot_sourceFrame :
    ∃ (A : Matrix J I R) (e : M ≅ graphSheaf (I := I) R),
      e.hom ≫ graphSheafInclusion b R A = i ∧
      e.inv ≫ i = graphSheafInclusion b R A ∧
      i ≫ (graphSheafRetraction b R ≫ e.inv) = 𝟙 M := by
  letI := affineQuotientPivot_source_isIso b R M i π hπ hk
  let e := affineFamilySourceIso b R M i
  have he := affineFamilySourceIso_hom_inclusion b R M i
  exact ⟨affineFamilyMatrix b R M i,e,he,affineFamilySourceIso_inv_inclusion b R M i,
    wholeIso_source_retraction e _ _ _ he (graphSheaf_retraction b R _)⟩

include hk in
/-- Same old affine universal presentation, derived from quotient pivot and exact kernel. -/
theorem affineQuotientPivot_sourcePresentation :
    ∃! q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J,
      AffineUniversalPresentation R b M i q := by
  letI := affineQuotientPivot_source_isIso b R M i π hπ hk
  exact (affineFamily_pivot_iff_universal R b M i).mp inferInstance

section CoordinateAlgebra
variable {X : Over (NaiveOrthogonal.Base (A := k))}
  (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
  {Q : X.left.Modules} (π : nativeFamilyCarrier (V := V) X ⟶ Q) (hπ : i ≫ π = 0)

/-- A precise pointwise quotient-pivot condition with EXPLICIT local kernel data.
No frame, classifier, or universal comparison is stored. -/
def HasAffineQuotientKernelPivots : Prop :=
  ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
    IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
      ∃ (b : Basis (I ⊕ J) k V)
        (_hk : IsLimit (KernelFork.ofι (nativeAffineFamilyInclusion a M i)
          (nativeAffineFamily_zero a M i π hπ))),
        IsIso (graphSheafSection b R ≫ nativeAffineFamilyProjection a π)

/-- Quotient pivots and exact whole local kernels suffice for the precise SOURCE class. -/
theorem hasAffineQuotientKernelPivots_sourceFrames
    (h : HasAffineQuotientKernelPivots (I := I) (J := J) M i π hπ) :
    HasAffineSplitFrames I X M i := by
  intro x
  obtain ⟨R,a,ha,hxa,b,hk,hp⟩ := h x
  letI := hp
  obtain ⟨A,e,he,hei,hr⟩ := affineQuotientPivot_sourceFrame b R _ _
    (nativeAffineFamilyProjection a π) (nativeAffineFamily_zero a M i π hπ) hk
  exact ⟨R,a,ha,hxa,e,graphSheafRetraction b R ≫ e.inv,hr⟩

variable (hc : IsColimit (CokernelCofork.ofπ π hπ))

include hc in
/-- A local universal source presentation gives an exact whole quotient kernel pivot. -/
theorem nativeAffinePresentation_quotientKernelPivot
    {S : CommAlgCat k} (a : NaiveOrthogonal.affineTest (A := k) S ⟶ X)
    (b : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) S ⟶ object k I J)
    (hq : AffineUniversalPresentation S b ((Scheme.Modules.pullback a.left).obj M)
      (nativeAffineFamilyInclusion a M i) q) :
    (Nonempty (IsLimit (KernelFork.ofι (nativeAffineFamilyInclusion a M i)
      (nativeAffineFamily_zero a M i π hπ)))) ∧
    IsIso (graphSheafSection b S ≫ nativeAffineFamilyProjection a π) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph S b _ _ q hq
  have hr := wholeIso_source_retraction e _ _ _ he (graphSheaf_retraction b S _)
  obtain ⟨A,d,hd,hs⟩ := nativeAffinePresentation_quotientFrame a M i π hπ hc b q hq
  exact ⟨⟨wholeRetraction_isKernel _ _ hr _ (nativeAffineFamily_zero a M i π hπ)
      (nativeAffineFamilyIsCokernel a M i π hπ hc)⟩,
    wholeIso_quotientBlock_isIso d _ _ hs⟩

include hc in
/-- Frames plus supplied cokernel supply exact quotient kernel pivots. -/
theorem hasAffineSplitFrames_quotientKernelPivots (b : Basis (I ⊕ J) k V)
    (hs : HasAffineSplitFrames I X M i) :
    HasAffineQuotientKernelPivots (I := I) (J := J) M i π hπ := by
  intro x
  obtain ⟨S,a,ha,hxa,c,q,hq,hu⟩ := nativeFamily_classification_at b M i hs x
  obtain ⟨⟨hk⟩,hp⟩ := nativeAffinePresentation_quotientKernelPivot M i π hπ hc a c q hq
  exact ⟨S,a,ha,hxa,c,hk,hp⟩

include hc in
/-- Exact quotient-kernel pivot reformulation of the SOURCE class, under the cokernel. -/
theorem hasAffineSplitFrames_iff_quotientKernelPivots (b : Basis (I ⊕ J) k V) :
    HasAffineSplitFrames I X M i ↔ HasAffineQuotientKernelPivots (I := I) (J := J) M i π hπ :=
  ⟨hasAffineSplitFrames_quotientKernelPivots M i π hπ hc b,
    hasAffineQuotientKernelPivots_sourceFrames M i π hπ⟩
include hc in
/-- Every scheme test preserves the quotient-kernel pivot property for these families. -/
theorem hasAffineQuotientKernelPivots_test (b : Basis (I ⊕ J) k V)
    (h : HasAffineQuotientKernelPivots (I := I) (J := J) M i π hπ)
    {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X) :
    HasAffineQuotientKernelPivots (I := I) (J := J)
      ((Scheme.Modules.pullback f.left).obj M) (nativeFamilyTestInclusion f M i)
      (nativeFamilyTestProjection f π) (nativeFamilyTest_zero f M i π hπ) :=
  hasAffineSplitFrames_quotientKernelPivots _ _ _ (nativeFamilyTest_zero f M i π hπ)
    (nativeFamilyTestIsCokernel f M i π hπ hc) b
    (hasAffineSplitFrames_test M i b (hasAffineQuotientKernelPivots_sourceFrames M i π hπ h) f)

omit M i π hπ hc in
/-- Every universal family has exact quotient kernel pivots, with no presentation premise. -/
theorem nativeUniversal_quotientKernelPivots
    (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    HasAffineQuotientKernelPivots (I := I) (J := J) (nativeUniversalSource v)
      (nativeUniversalInclusion v) (nativeUniversalProjection v) (nativeUniversal_zero v) := by
  intro x
  obtain ⟨S,a,ha,hxa,c,q,hq,hu⟩ := nativeUniversal_locallyPresented v x
  obtain ⟨⟨hk⟩,hp⟩ := nativeAffinePresentation_quotientKernelPivot _ _ _
    (nativeUniversal_zero v) (nativeUniversalIsCokernel v) a c q hq
  exact ⟨S,a,ha,hxa,c,hk,hp⟩

omit M i π hπ hc in
/-- Family DATA yields quotient kernel pivots, without extra exactness or source-frame input. -/
theorem nativeFamily_quotientKernelPivots (b : Basis (I ⊕ J) k V)
    (F : SplitQuotientFamily (V := V) I X) :
    HasAffineQuotientKernelPivots (I := I) (J := J) (familySource F) (familyInclusion F)
      (familyProjection F) (familyZero F) :=
  hasAffineSplitFrames_quotientKernelPivots _ _ _ (familyZero F) (familyIsCokernel F) b (familyFrames F)

end CoordinateAlgebra

end LocalDensityMass.SubspaceGraphChart
