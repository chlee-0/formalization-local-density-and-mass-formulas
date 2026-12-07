import LocalDensityMass.Foundations.FlagVarieties.Families.FlagStabilizerConnected

/-! Vector subspaces extracted from the same rational flag families.
The whole source diagrams determine ranks and ordered incidence.
No solvability, Borel maximum or whole fixedness premise is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']

/-- A field-valued map lies wholly in one open graph chart. -/
theorem rationalChart_exists
    (v : NaiveOrthogonal.affineTest (A := k) k ⟶
      basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    ∃ (b : Basis (I ⊕ J) k V)
      (p : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J),
      p ≫ basisGluedChartOver b = v := by
  obtain ⟨b,y,hy⟩ := basisGluedChart_jointly_surjective (v.left (IsLocalRing.closedPoint k))
  let j := basisGluedChartOver b
  letI := basisGluedChartOver_open b
  letI : Subsingleton (NaiveOrthogonal.affineTest (A := k) k).left :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
  have hr : Set.range v.left ⊆ Set.range j.left := by
    rintro z ⟨x,rfl⟩
    have hx : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst x
    exact ⟨y,hy⟩
  let p := IsOpenImmersion.lift j.left v.left hr
  have hp : p ≫ j.left = v.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b,Over.homMk p ?_,Over.OverMorphism.ext hp⟩
  rw [← j.w,← Category.assoc,hp]
  exact v.w

/-- Chosen chart DATA with its literal whole factorization equation. -/
def rationalChart
    (v : NaiveOrthogonal.affineTest (A := k) k ⟶
      basisGluedOver (k := k) (V := V) (I := I) (J := J)) :
    Σ b : Basis (I ⊕ J) k V,
      {p : NaiveOrthogonal.affineTest (A := k) k ⟶ object k I J //
        p ≫ basisGluedChartOver b = v} :=
  ⟨(rationalChart_exists v).choose,(rationalChart_exists v).choose_spec.choose,
    (rationalChart_exists v).choose_spec.choose_spec⟩

/-- The graph in the vector space, using the tensor-unit Iso. -/
def rationalGraphSubspace (b : Basis (I ⊕ J) k V) (A : Matrix J I k) : Submodule k V :=
  (scalarGraph b k A).map (TensorProduct.lid k V).toLinearMap

/-- The left block has its exact prescribed rank, including rank zero. -/
theorem rationalGraphSubspace_finrank (b : Basis (I ⊕ J) k V) (A : Matrix J I k) :
    finrank k (rationalGraphSubspace b A) = Fintype.card I := by
  rw [rationalGraphSubspace,LinearEquiv.finrank_map_eq,← scalarEmbedding_range]
  have hi : Function.Injective (scalarEmbedding b k A) := by
    apply Function.LeftInverse.injective (g := scalarRetraction b k)
    intro x
    exact congrArg (fun f : (I → k) →ₗ[k] (I → k) => f x) (scalarEmbedding_retraction b k A)
  simpa using LinearMap.finrank_range_of_inj hi

variable (b : Basis (I ⊕ J) k V)
  (F : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k))

/-- The vector subspace is derived from the family, not supplied as a field. -/
def rationalFamilySubspace : Submodule k V :=
  let c := rationalChart (nativeQuotientFamilyClassifier b F)
  rationalGraphSubspace c.1
    ((coordinates c.2.val).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k))

/-- The same source and inclusion have a whole field graph presentation. -/
theorem rationalFamily_presentation :
    let c := rationalChart (nativeQuotientFamilyClassifier b F)
    AffineUniversalPresentation k c.1
      ((Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).obj (quotientFamilySource F))
      (nativeAffineFamilyInclusion (𝟙 (NaiveOrthogonal.affineTest (A := k) k))
        (quotientFamilySource F) (quotientFamilyInclusion F)) c.2.val := by
  let v := nativeQuotientFamilyClassifier b F
  let d := rationalChart v
  have hd : (𝟙 (NaiveOrthogonal.affineTest (A := k) k)) ≫ v = d.2.val ≫ basisGluedChartOver d.1 := by
    simpa only [Category.id_comp] using d.2.property.symm
  exact nativeLocallyPresented_affine_factor (v := v) (R := k)
    (quotientFamilySource F) (quotientFamilyInclusion F)
    (nativeQuotientFamilyClassifier_presented b F)
    (𝟙 (NaiveOrthogonal.affineTest (A := k) k)) d.1 d.2.val hd

/-- The derived vector subspace has its stage's rank. -/
theorem rationalFamilySubspace_finrank :
    finrank k (rationalFamilySubspace b F) = Fintype.card I :=
  rationalGraphSubspace_finrank _ _

variable (c : Basis (I' ⊕ J') k V)
  (G : FramedQuotientFamily (V := V) J' (NaiveOrthogonal.affineTest (A := k) k))

/-- Whole incidence implies vector-subspace containment at the field test. -/
theorem rationalFamilySubspace_le (h : QuotientFamilyIncidence F G) :
    rationalFamilySubspace b F ≤ rationalFamilySubspace c G := by
  let d := rationalChart (nativeQuotientFamilyClassifier b F)
  let e := rationalChart (nativeQuotientFamilyClassifier c G)
  let M := (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).obj (quotientFamilySource F)
  let N := (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).obj (quotientFamilySource G)
  let i := nativeAffineFamilyInclusion (𝟙 (NaiveOrthogonal.affineTest (A := k) k))
    (quotientFamilySource F) (quotientFamilyInclusion F)
  let j := nativeAffineFamilyInclusion (𝟙 (NaiveOrthogonal.affineTest (A := k) k))
    (quotientFamilySource G) (quotientFamilyInclusion G)
  have hp := rationalFamily_presentation b F
  have hq := rationalFamily_presentation c G
  obtain ⟨a,ha,_⟩ := h
  have hf : (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map a ≫ j = i := by
    change (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map a ≫
      ((Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map (quotientFamilyInclusion G) ≫
        (nativeAffineCarrierIso (𝟙 (NaiveOrthogonal.affineTest (A := k) k))).hom) = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ (nativeAffineCarrierIso (𝟙 (NaiveOrthogonal.affineTest (A := k) k))).hom)
        (((Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map_comp a
          (quotientFamilyInclusion G)).symm.trans
          (congrArg (fun z => (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map z) ha)))
  obtain ⟨z,hz⟩ := affineUniversalPresentation_graph k e.1 N j e.2.val hq
  let r0 := graphSheafRetraction e.1 k ≫ z.inv
  have hjr : j ≫ r0 = 𝟙 N := wholeIso_source_retraction
    (C := (Spec (CommRingCat.of k)).Modules) z j
      (graphSheafInclusion e.1 k ((coordinates e.2.val).map (NaiveOrthogonal.affineGlobalEquiv (A := k) k)))
      (graphSheafRetraction e.1 k) hz (graphSheaf_retraction e.1 k _)
  have hu : Function.Injective (fun f : M ⟶ N => f ≫ j) := by
    intro f g hfg
    have hf0 : (f ≫ j) ≫ r0 = f := (Category.assoc _ _ _).trans
      ((congrArg (fun t => f ≫ t) hjr).trans (Category.comp_id _))
    have hg0 : (g ≫ j) ≫ r0 = g := (Category.assoc _ _ _).trans
      ((congrArg (fun t => g ≫ t) hjr).trans (Category.comp_id _))
    exact hf0.symm.trans ((congrArg (fun t => t ≫ r0) hfg).trans hg0)
  have hh := (affineUniversalPresentations_incidence_iff d.1 e.1 M N i j d.2.val e.2.val hp hq).mp
    ⟨(Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := k) k).left))).map a,hf,
      fun g hg => hu (hg.trans hf.symm)⟩
  have hs := (scalarGraph_incidence_change_iff d.1 e.1
    (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom
    (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective
    (coordinates d.2.val) (coordinates e.2.val)).mpr hh
  exact Submodule.map_mono hs

omit c G in
/-- Whole source AND quotient family equivalence preserves the derived vector subspace. -/
theorem rationalFamilySubspace_same
    (G : FramedQuotientFamily (V := V) J (NaiveOrthogonal.affineTest (A := k) k))
    (h : QuotientFamilySame F G) : rationalFamilySubspace b F = rationalFamilySubspace b G := by
  obtain ⟨e,he,d,hd⟩ := h
  letI := quotientFamilyMono F
  letI := quotientFamilyMono G
  apply le_antisymm
  · apply rationalFamilySubspace_le b F b G
    exact ⟨e.hom,he,fun f hf => (cancel_mono (quotientFamilyInclusion G)).mp (hf.trans he.symm)⟩
  · apply rationalFamilySubspace_le b G b F
    have hi := wholeIso_inverse_inclusion e _ _ he
    exact ⟨e.inv,hi,fun f hf => (cancel_mono (quotientFamilyInclusion F)).mp (hf.trans hi.symm)⟩


/-- Ordered subspaces with the same complete rank profile form a complete flag. -/
theorem vectorFlag_complete_of_profile [Module.Finite k V]
    (s : List (Submodule k V)) (w : Fin s.length → Submodule k V)
    (hw : Monotone w) (hd : ∀ i, finrank k (w i) = finrank k (s.get i))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (List.ofFn w).IsChain CompleteFlagBasis.step ∧
      (List.ofFn w).head? = some ⊥ ∧ (List.ofFn w).getLast? = some ⊤ := by
  have hchain : (List.ofFn w).IsChain CompleteFlagBasis.step := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hn : i+1 < s.length := by simpa only [List.length_ofFn] using hi
    have hsr := (List.isChain_iff_getElem.mp hs) i hn
    have hstep : CompleteFlagBasis.step (w ⟨i,by omega⟩) (w ⟨i+1,hn⟩) := by
      constructor
      · exact hw (show (⟨i,by omega⟩ : Fin s.length) ≤ ⟨i+1,hn⟩ from Nat.le_succ i)
      · rw [hd,hd]
        exact hsr.2
    simpa only [List.getElem_ofFn] using hstep
  have hhead : (List.ofFn w).head? = some ⊥ := by
    cases s with
    | nil => simp at hh
    | cons A tail =>
      have hA : A = ⊥ := Option.some.inj hh
      have hz : finrank k (w 0) = 0 := (hd 0).trans (by
        change finrank k A = 0
        rw [hA,finrank_bot])
      have hw0 : w 0 = ⊥ := Submodule.finrank_eq_zero.mp hz
      simp only [List.ofFn_succ,List.head?_cons,hw0]
  have hlast : (List.ofFn w).getLast? = some ⊤ := by
    cases s with
    | nil => simp at hl
    | cons A tail =>
      have htop : (A::tail).get (Fin.last tail.length) = ⊤ := by
        have he := hl
        rw [← List.ofFn_get (A::tail),List.ofFn_succ'] at he
        simpa using he
      have hdtop : finrank k (w (Fin.last tail.length)) = finrank k V :=
        (hd _).trans (by rw [htop,finrank_top])
      have hwtop : w (Fin.last tail.length) = ⊤ := Submodule.eq_top_of_finrank_eq hdtop
      rw [List.ofFn_succ']
      simpa [List.concat_eq_append,hwtop] using congrArg some hwtop
  exact ⟨hchain,hhead,hlast⟩

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))




/-- The same represented class gives families on the canonical field test. -/
def quotientFieldFlagRationalFamily
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagFamily D m hm K s
      (X := NaiveOrthogonal.affineTest (A := K) K) :=
  L.quotientFieldFlagPullback D m hm K s bs
    (toUnit (NaiveOrthogonal.affineTest (A := K) K))
    (L.quotientFieldUniversalFlag D m hm K s bs
      (L.quotientFieldFlagClassEquiv D m hm K s bs q))

/-- The whole classifier is the exact canonical pullback of the classifying morphism. -/
theorem quotientFieldFlagRationalFamily_classifier
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagClassifier D m hm K s bs
      (L.quotientFieldFlagRationalFamily D m hm K s bs q) =
      toUnit (NaiveOrthogonal.affineTest (A := K) K) ≫
        L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  rw [quotientFieldFlagRationalFamily,
    L.quotientFieldFlagClassifier_pullback,
    L.quotientFieldFlagClassifier_universal]

/-- Derived vector subspace at EACH stage. No space is supplied. -/
def quotientFieldFlagRationalSubspace
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (t : Fin s.length) : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K) :=
  rationalFamilySubspace (bs t)
    ((L.quotientFieldFlagRationalFamily D m hm K s bs q).val t)

/-- Every derived stage retains its rank, including rank zero. -/
theorem quotientFieldFlagRationalSubspace_finrank
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (t : Fin s.length) :
    finrank K (L.quotientFieldFlagRationalSubspace D m hm K s bs q t) =
      finrank K (s.get t) := by
  exact (rationalFamilySubspace_finrank (bs t)
    ((L.quotientFieldFlagRationalFamily D m hm K s bs q).val t)).trans
      (Fintype.card_fin _)


/-- All incidences give ordered vector subspaces. -/
theorem quotientFieldFlagRationalSubspace_monotone
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Monotone (L.quotientFieldFlagRationalSubspace D m hm K s bs q) := by
  intro i j hij
  apply rationalFamilySubspace_le (bs i) _ (bs j) _
  exact (L.quotientFieldFlagRationalFamily D m hm K s bs q).property ⟨(i,j),hij⟩

/-- The whole map, not only its point-set range, has the selected field graph diagram. -/
theorem quotientFieldFlagRationalSubspace_source_graph
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) (t : Fin s.length) :
    let F0 := (L.quotientFieldFlagRationalFamily D m hm K s bs q).val t
    let d := rationalChart (nativeQuotientFamilyClassifier (bs t) F0)
    let A0 := (coordinates d.2.val).map (NaiveOrthogonal.affineGlobalEquiv (A := K) K)
    L.quotientFieldFlagRationalSubspace D m hm K s bs q t = rationalGraphSubspace d.1 A0 ∧
      ∃ e : (Scheme.Modules.pullback (𝟙 ((NaiveOrthogonal.affineTest (A := K) K).left))).obj
        (quotientFamilySource F0) ≅ graphSheaf (I := Fin (finrank K (s.get t))) K,
        e.hom ≫ graphSheafInclusion d.1 K A0 =
          nativeAffineFamilyInclusion (𝟙 (NaiveOrthogonal.affineTest (A := K) K))
            (quotientFamilySource F0) (quotientFamilyInclusion F0) := by
  dsimp only
  refine ⟨rfl,?_⟩
  exact affineUniversalPresentation_graph K _ _ _ _
    (rationalFamily_presentation (bs t)
      ((L.quotientFieldFlagRationalFamily D m hm K s bs q).val t))

/-- Ordered list of the derived vector subspaces, including an empty list. -/
def quotientFieldFlagRationalVectorFlag
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :=
  List.ofFn (L.quotientFieldFlagRationalSubspace D m hm K s bs q)


/-- Complete ranks and incidence produce a complete vector flag. -/
theorem quotientFieldFlagRationalVectorFlag_complete
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q).IsChain CompleteFlagBasis.step ∧
      (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q).head? = some ⊥ ∧
      (L.quotientFieldFlagRationalVectorFlag D m hm K s bs q).getLast? = some ⊤ :=
  vectorFlag_complete_of_profile s _
    (L.quotientFieldFlagRationalSubspace_monotone D m hm K s bs q)
    (L.quotientFieldFlagRationalSubspace_finrank D m hm K s bs q) hs hh hl

/-- The same carrier obtains a basis adapted to the represented complete flag. -/
theorem quotientFieldFlagRationalVectorFlag_basis
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hs : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
        L.quotientFieldFlagRationalVectorFlag D m hm K s bs q := by
  have h := L.quotientFieldFlagRationalVectorFlag_complete D m hm K s bs q hs hh hl
  exact CompleteFlagBasis.basis_of_flag _ h.1 h.2.1 h.2.2

/-- Every represented class with the same chosen-Borel rank profile has an adapted basis. -/
theorem quotientFieldBorelFlagRationalVectorFlag_basis
    (bs0 : ∀ t : Fin ((L.quotientFieldBorelChevalleyFlag D m hm K)).length, Basis
      ((Fin (Module.finrank K (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))) ⊕
        (Fin (Module.finrank K (complement (((L.quotientFieldBorelChevalleyFlag D m hm K)).get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))
    (q : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint)) :
    ∃ N : ℕ, ∃ c : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ j : Fin N, Submodule.span K {v | ∃ i : Fin N, i.val < j.val+1 ∧ c i = v} ∈
        L.quotientFieldFlagRationalVectorFlag D m hm K
          (L.quotientFieldBorelChevalleyFlag D m hm K) bs0 q := by
  exact L.quotientFieldFlagRationalVectorFlag_basis D m hm K _ bs0 q
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))
    rfl (L.quotientFieldBorelChevalleyFlag_last D m hm K)

end LocalDensityMass.BasedLattice
