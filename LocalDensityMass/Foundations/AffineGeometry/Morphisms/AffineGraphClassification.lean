import LocalDensityMass.Foundations.FlatDescent.AffineGraphUniversalPullback

/-! Exact classification within ONE old affine pivot chart. No open-cover theorem is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A whole triangle factors through the same universal comparison. -/
theorem wholeIso_source_present {C : Type*} [Category C] {M U G E D : C}
    (e : M ≅ U) (a : U ≅ G) (c : E ≅ D) (u : U ⟶ E) (j : G ⟶ D)
    (i : M ⟶ D) (ha : a.hom ≫ j = u ≫ c.hom)
    (he : e.hom ≫ u ≫ c.hom = i) : (e ≪≫ a).hom ≫ j = i := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [ha, he]

/-- The entire inclusion and its retraction force the pivot to be an Iso. -/
theorem wholeIso_pivot_of_presentation {C : Type*} [Category C] {M G D : C}
    (e : M ≅ G) (j : G ⟶ D) (r : D ⟶ G) (i : M ⟶ D)
    (hj : j ≫ r = 𝟙 G) (he : e.hom ≫ j = i) : IsIso (i ≫ r) := by
  have h : i ≫ r = e.hom := by rw [← he, Category.assoc, hj, Category.comp_id]
  rw [h]
  infer_instance

/-- The same universal comparison is unique through the whole old split inclusion. -/
theorem wholeIso_source_lift_unique {C : Type*} [Category C] {M U G E D : C}
    (a : U ≅ G) (c : E ≅ D) (u : U ⟶ E) (j : G ⟶ D)
    (r : D ⟶ G) (hj : j ≫ r = 𝟙 G)
    (ha : a.hom ≫ j = u ≫ c.hom) (e e' : M ≅ U) (i : M ⟶ D)
    (he : e.hom ≫ u ≫ c.hom = i) (he' : e'.hom ≫ u ≫ c.hom = i) : e = e' := by
  haveI : Mono j := mono_of_mono_fac hj
  apply Iso.ext
  apply (cancel_mono a.hom).mp
  apply (cancel_mono j).mp
  simp only [Category.assoc]
  rw [ha, he, he']

/-- Isomorphic sources preserve the entire universal presentation diagram. -/
theorem wholeIso_source_present_transport {C : Type*} [Category C] {M N U E D : C}
    (e : M ≅ N) (a : N ≅ U) (u : U ⟶ E) (c : E ≅ D)
    (i : M ⟶ D) (j : N ⟶ D) (ha : a.hom ≫ u ≫ c.hom = j)
    (he : e.hom ≫ j = i) : (e ≪≫ a).hom ≫ u ≫ c.hom = i := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [ha, he]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (R : Type u) [CommRing R] [Algebra k R] (b : Basis (I ⊕ J) k V)
  (M : (Spec (CommRingCat.of R)).Modules)
  (i : M ⟶ carrierSheaf (k := k) (V := V) R)

/-- An OLD chart point represents the whole source through its canonical carrier. -/
def AffineUniversalPresentation (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J) : Prop :=
  ∃ e : M ≅ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)),
    e.hom ≫ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map
      atlasKernelInclusion ≫ (affineAtlasCarrierIso R b q).hom = i

/-- Any universal presentation gives exactly the OLD whole graph normal form. -/
theorem affineUniversalPresentation_graph
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b M i q) :
    ∃ e : M ≅ graphSheaf (I := I) R,
      e.hom ≫ graphSheafInclusion b R
        ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) = i := by
  obtain ⟨e,he⟩ := h
  exact ⟨e ≪≫ affineAtlasGraphIso R b q,
    wholeIso_source_present e _ _ _ _ _ (affineAtlasGraphIso_inclusion R b q) he⟩

/-- Existence of a universal presentation PROVES the old affine pivot condition. -/
theorem affineUniversalPresentation_pivot
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b M i q) : IsIso (i ≫ graphSheafRetraction b R) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b M i q h
  exact wholeIso_pivot_of_presentation e _ _ _ (graphSheaf_retraction b R _) he

variable [IsIso (i ≫ graphSheafRetraction b R)]

/-- The same extracted OLD affine chart point actually presents the arbitrary family. -/
theorem affineFamilyPoint_presentation :
    AffineUniversalPresentation R b M i (affineFamilyPoint b R M i) :=
  ⟨affineFamilyUniversalSourceIso R b M i, affineFamilyUniversalSourceIso_inclusion R b M i⟩

/-- The OLD section-ring convention is exactly the same whole normalized chart matrix. -/
theorem affineChartMatrix_sections
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J) :
    (coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R) =
      (coordinates q).map (StructureSheaf.globalSectionsIso (CommRingCat.of R)).inv := by
  ext j l
  exact congrArg (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ CommRingCat.of R => f (coordinates q j l))
    (affineGlobalEquiv_eq_sections (k := k) R)

/-- A universal pullback presentation forces EXACTLY the same extracted OLD point. -/
theorem affineFamilyPoint_unique_presentation
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b M i q) : q = affineFamilyPoint b R M i := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b M i q h
  apply affineFamilyPoint_unique b R M i q
  exact (affineChartMatrix_sections (k := k) (I := I) (J := J) R q).symm.trans
    (affineFamilyMatrix_unique b R M i _ e he)

/-- Exactly one OLD affine chart point has the whole universal source pullback diagram. -/
theorem affineFamilyPoint_existsUnique_presentation :
    ∃! q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J,
      AffineUniversalPresentation R b M i q :=
  ⟨affineFamilyPoint b R M i, affineFamilyPoint_presentation R b M i,
    fun q h => affineFamilyPoint_unique_presentation R b M i q h⟩

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Exact universal chart classification is equivalent to the pivot, with NO assumed pivot. -/
theorem affineFamily_pivot_iff_universal :
    IsIso (i ≫ graphSheafRetraction b R) ↔
      ∃! q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J,
        AffineUniversalPresentation R b M i q := by
  constructor
  · intro h
    letI := h
    exact affineFamilyPoint_existsUnique_presentation R b M i
  · rintro ⟨q,hq,_⟩
    exact affineUniversalPresentation_pivot R b M i q hq

/-- The classifying Scheme arrow is unique AMONG all points of the same old chart. -/
theorem affineFamilyPoint_glued_unique
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b M i q) :
    q.left ≫ basisGluedChart b = (affineFamilyPoint b R M i).left ≫ basisGluedChart b := by
  exact congrArg (fun z : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J =>
    z.left ≫ basisGluedChart b) (affineFamilyPoint_unique_presentation R b M i q h)

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- The entire comparison is itself unique for each OLD chart point. -/
theorem affineUniversalPresentation_source_unique
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (e e' : M ≅ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).obj
      (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)))
    (he : e.hom ≫ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map
      atlasKernelInclusion ≫ (affineAtlasCarrierIso R b q).hom = i)
    (he' : e'.hom ≫ (Scheme.Modules.pullback (q.left ≫ basisGluedChart b)).map
      atlasKernelInclusion ≫ (affineAtlasCarrierIso R b q).hom = i) : e = e' := by
  exact wholeIso_source_lift_unique (affineAtlasGraphIso R b q)
    (affineAtlasCarrierIso R b q) _ _ (graphSheafRetraction b R)
    (graphSheaf_retraction b R _) (affineAtlasGraphIso_inclusion R b q) e e' i he he'

/-- Existence and uniqueness retain the exact old universal comparison. -/
theorem affineFamilyUniversalSourceIso_existsUnique :
    ∃! e : M ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasKernelSheaf (k := k) (V := V) (I := I) (J := J)),
      e.hom ≫ (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasKernelInclusion ≫ (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).hom = i :=
  ⟨affineFamilyUniversalSourceIso R b M i, affineFamilyUniversalSourceIso_inclusion R b M i,
    fun e he => affineUniversalPresentation_source_unique R b M i _ e _ he
      (affineFamilyUniversalSourceIso_inclusion R b M i)⟩

omit [IsIso (i ≫ graphSheafRetraction b R)] in
/-- Source-family isomorphisms transport a universal presentation, without a pivot premise. -/
theorem affineUniversalPresentation_iso_transport
    (N : (Spec (CommRingCat.of R)).Modules) (j : N ⟶ carrierSheaf (k := k) (V := V) R)
    (e : M ≅ N) (he : e.hom ≫ j = i)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b N j q) : AffineUniversalPresentation R b M i q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨e ≪≫ a, wholeIso_source_present_transport e a _ _ i j ha he⟩

/-- Isomorphic affine-pivot families have the same OLD classifying point. -/
theorem affineFamilyPoint_iso_invariant
    (N : (Spec (CommRingCat.of R)).Modules) (j : N ⟶ carrierSheaf (k := k) (V := V) R)
    [IsIso (j ≫ graphSheafRetraction b R)] (e : M ≅ N) (he : e.hom ≫ j = i) :
    affineFamilyPoint b R N j = affineFamilyPoint b R M i := by
  exact affineFamilyPoint_unique_presentation R b M i _
    (affineUniversalPresentation_iso_transport R b M i N j e he _
      (affineFamilyPoint_presentation R b N j))

variable {Q : (Spec (CommRingCat.of R)).Modules}
  (π : carrierSheaf (k := k) (V := V) R ⟶ Q) (hπ : i ≫ π = 0)
  (hc : IsColimit (CokernelCofork.ofπ π hπ))

/-- The whole cokernel property forces uniqueness of the universal quotient comparison. -/
theorem affineFamilyUniversalQuotientIso_unique
    (e : Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)))
    (he : π ≫ e.hom = (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
      (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
        atlasQuotientProjection) : e = affineFamilyUniversalQuotientIso R b M i π hπ hc := by
  apply Iso.ext
  apply Cofork.IsColimit.hom_ext hc
  change π ≫ e.hom = π ≫ (affineFamilyUniversalQuotientIso R b M i π hπ hc).hom
  exact he.trans (affineFamilyUniversalQuotientIso_projection R b M i π hπ hc).symm

include hπ hc in
/-- Existence and uniqueness retain the same whole quotient projection diagram. -/
theorem affineFamilyUniversalQuotientIso_existsUnique :
    ∃! e : Q ≅ (Scheme.Modules.pullback
      ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).obj
        (atlasQuotientSheaf (k := k) (V := V) (I := I) (J := J)),
      π ≫ e.hom = (affineAtlasCarrierIso R b (affineFamilyPoint b R M i)).inv ≫
        (Scheme.Modules.pullback ((affineFamilyPoint b R M i).left ≫ basisGluedChart b)).map
          atlasQuotientProjection :=
  ⟨affineFamilyUniversalQuotientIso R b M i π hπ hc,
    affineFamilyUniversalQuotientIso_projection R b M i π hπ hc,
    fun e he => affineFamilyUniversalQuotientIso_unique R b M i π hπ hc e he⟩

end LocalDensityMass.SubspaceGraphChart
