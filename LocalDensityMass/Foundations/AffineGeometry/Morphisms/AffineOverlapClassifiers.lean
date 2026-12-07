import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffinePivotRefinement
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineGraphCrossChart
import LocalDensityMass.Foundations.AffineGeometry.Points.AffineSchemeTestExt

/-! Equal composite affine tests compare universal presentations of the same family.
Affine cover presentations glue to a global classifier. No quotient-family representability is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- The whole graph normal form also gives the same universal presentation. -/
theorem wholeIso_graph_present {C : Type*} [Category C] {M U G E D : C}
    (e : M ≅ G) (a : U ≅ G) (c : E ≅ D) (u : U ⟶ E) (j : G ⟶ D)
    (i : M ⟶ D) (ha : a.hom ≫ j = u ≫ c.hom) (he : e.hom ≫ j = i) :
    (e ≪≫ a.symm).hom ≫ u ≫ c.hom = i := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← ha, a.inv_hom_id_assoc, he]

/-- Equality on chart intersections detects the two whole receiving arrows. -/
theorem whole_square_map_eq {C : Type*} [Category C] {P A B X Z : C}
    (p : P ⟶ A) (t : P ⟶ B) (a : A ⟶ X) (d : B ⟶ X) (v w : X ⟶ Z)
    (q : A ⟶ Z) (r : B ⟶ Z) (hs : p ≫ a = t ≫ d)
    (hv : a ≫ v = q) (hw : d ≫ w = r) (hq : p ≫ q = t ≫ r) :
    p ≫ (a ≫ v) = p ≫ (a ≫ w) := by
  rw [hv, hq, ← hw, ← Category.assoc, ← hs, Category.assoc]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

/-- Whole graph form is equivalent to the universal pullback at the specified OLD point. -/
theorem affineUniversalPresentation_iff_graph (b : Basis (I ⊕ J) k V)
    (M : (Spec (CommRingCat.of R)).Modules) (i : M ⟶ carrierSheaf (k := k) (V := V) R)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J) :
    AffineUniversalPresentation R b M i q ↔
      ∃ e : M ≅ graphSheaf (I := I) R,
        e.hom ≫ graphSheafInclusion b R
          ((coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R)) = i := by
  constructor
  · exact affineUniversalPresentation_graph R b M i q
  · rintro ⟨e,he⟩
    exact ⟨e ≪≫ (affineAtlasGraphIso R b q).symm,
      wholeIso_graph_present e _ _ _ _ _ (affineAtlasGraphIso_inclusion R b q) he⟩

/-- Every affine receiving test transports universal presentations, with no pivot premise. -/
theorem affineUniversalPresentation_test (b : Basis (I ⊕ J) k V)
    (M : (Spec (CommRingCat.of R)).Modules) (i : M ⟶ carrierSheaf (k := k) (V := V) R)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : AffineUniversalPresentation R b M i q)
    (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) R) :
    AffineUniversalPresentation S b ((Scheme.Modules.pullback f.left).obj M)
      (affineFamilyTestInclusion f M i) (f ≫ q) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b M i q h
  apply (affineUniversalPresentation_iff_graph b _ _ _).mpr
  exact ⟨(Scheme.Modules.pullback f.left).mapIso e ≪≫ affineTestGraphIso f,
    wholeIso_family_test_triangle (Scheme.Modules.pullback f.left) e _ i he
      (affineTestGraphIso f) (affineTestCarrierIso (V := V) f) _
      (affineTestGraphIso_inclusion f b q)⟩

variable {X : Over (NaiveOrthogonal.Base (A := k))}

section EqualTests
variable (j l : NaiveOrthogonal.affineTest (A := k) R ⟶ X) (h : j = l)

/-- Equality of affine tests preserves the entire carrier via the exact pullbackCongr. -/
theorem nativeAffineCarrierIso_congr :
    (Scheme.Modules.pullbackCongr (congrArg (fun v : NaiveOrthogonal.affineTest (A := k) R ⟶ X => v.left) h)).app
        (nativeFamilyCarrier (V := V) X) ≪≫ nativeAffineCarrierIso (V := V) l =
      nativeAffineCarrierIso (V := V) j := by
  subst l
  rfl

/-- The exact comparison commutes with the whole directly restricted inclusion. -/
theorem nativeAffineFamilyInclusion_congr (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := V) X) :
    ((Scheme.Modules.pullbackCongr (congrArg (fun v : NaiveOrthogonal.affineTest (A := k) R ⟶ X => v.left) h)).app M).hom ≫
      nativeAffineFamilyInclusion l M i = nativeAffineFamilyInclusion j M i := by
  subst l
  change (𝟙 _) ≫ nativeAffineFamilyInclusion j M i = _
  exact Category.id_comp _

include h in
/-- Presentations transport along equal tests, with the same specified OLD point. -/
theorem nativeAffinePresentation_congr (b : Basis (I ⊕ J) k V) (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := V) X)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) q) :
    AffineUniversalPresentation R b ((Scheme.Modules.pullback l.left).obj M)
      (nativeAffineFamilyInclusion l M i) q := by
  subst l
  exact hq

end EqualTests

variable (j : NaiveOrthogonal.affineTest (A := k) R ⟶ X)
  (M : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)

/-- The classifier pulled to an affine test presents the DIRECT global restriction. -/
theorem nativeAffinePresentation_comp (b : Basis (I ⊕ J) k V)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
      (nativeAffineFamilyInclusion j M i) q)
    (f : NaiveOrthogonal.affineTest (A := k) T ⟶ NaiveOrthogonal.affineTest (A := k) R) :
    AffineUniversalPresentation T b ((Scheme.Modules.pullback (f ≫ j).left).obj M)
      (nativeAffineFamilyInclusion (f ≫ j) M i) (f ≫ q) := by
  have ht : ((Scheme.Modules.pullbackComp f.left j.left).app M).inv ≫
      affineFamilyTestInclusion f _ (nativeAffineFamilyInclusion j M i) =
        nativeAffineFamilyInclusion (f ≫ j) M i := by
    rw [nativeAffineFamilyInclusion_comp j M i f]
    exact ((Scheme.Modules.pullbackComp f.left j.left).app M).inv_hom_id_assoc _
  exact affineUniversalPresentation_iso_transport T b _
    (nativeAffineFamilyInclusion (f ≫ j) M i) _
    (affineFamilyTestInclusion f _ (nativeAffineFamilyInclusion j M i))
    ((Scheme.Modules.pullbackComp f.left j.left).app M).symm ht _
    (affineUniversalPresentation_test b _ _ q hq f)

variable (l : NaiveOrthogonal.affineTest (A := k) S ⟶ X)
  (f : NaiveOrthogonal.affineTest (A := k) T ⟶ NaiveOrthogonal.affineTest (A := k) R)
  (g : NaiveOrthogonal.affineTest (A := k) T ⟶ NaiveOrthogonal.affineTest (A := k) S)
  (h : f ≫ j = g ≫ l)
  (b c : Basis (I ⊕ J) k V)
  (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
  (r : NaiveOrthogonal.affineTest (A := k) S ⟶ object k I J)
  (hq : AffineUniversalPresentation R b ((Scheme.Modules.pullback j.left).obj M)
    (nativeAffineFamilyInclusion j M i) q)
  (hr : AffineUniversalPresentation S c ((Scheme.Modules.pullback l.left).obj M)
    (nativeAffineFamilyInclusion l M i) r)

include h hq hr in
/-- Equal composite tests give cross-chart equality in the same glued Over Scheme. -/
theorem nativeAffinePresentations_overlap_eq :
    (f ≫ q) ≫ basisGluedChartOver b = (g ≫ r) ≫ basisGluedChartOver c := by
  have hb := nativeAffinePresentation_comp j M i b q hq f
  have hc := nativeAffinePresentation_comp l M i c r hr g
  have hb' := nativeAffinePresentation_congr (f ≫ j) (g ≫ l) h b M i (f ≫ q) hb
  exact affineUniversalPresentation_cross_glued T b c _ _ _ _ hb' hc

include h hq hr in
/-- The corresponding entire Scheme maps agree, not merely their point images. -/
theorem nativeAffinePresentations_overlap_eq_left :
    f.left ≫ q.left ≫ basisGluedChart b = g.left ≫ r.left ≫ basisGluedChart c := by
  have hh := congrArg (fun v : NaiveOrthogonal.affineTest (A := k) T ⟶
      basisGluedOver (k := k) (V := V) (I := I) (J := J) => v.left)
    (nativeAffinePresentations_overlap_eq j M i l f g h b c q r hq hr)
  change (f.left ≫ q.left) ≫ basisGluedChart b =
    (g.left ≫ r.left) ≫ basisGluedChart c at hh
  simpa only [Category.assoc] using hh


include h hq hr in
/-- The same OLD regular overlap has a unique lift with both exact receiving projections. -/
theorem nativeAffinePresentations_overlap_existsUnique :
    ∃! z : NaiveOrthogonal.affineTest (A := k) T ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapInclusion (basisMatrix b c) = f ≫ q ∧
        z ≫ overlapSender (basisMatrix b c) = g ≫ r := by
  have hb := nativeAffinePresentation_comp j M i b q hq f
  have hc := nativeAffinePresentation_comp l M i c r hr g
  have hb' := nativeAffinePresentation_congr (f ≫ j) (g ≫ l) h b M i (f ≫ q) hb
  exact affineUniversalPresentation_overlap_existsUnique T b c _ _ _ _ hb' hc

include hq hr in
/-- Arbitrary common Scheme tests compare the presented classifiers, by affine detection. -/
theorem nativeAffinePresentations_common_eq
    {Y : Over (NaiveOrthogonal.Base (A := k))}
    (a : Y ⟶ NaiveOrthogonal.affineTest (A := k) R)
    (d : Y ⟶ NaiveOrthogonal.affineTest (A := k) S) (had : a ≫ j = d ≫ l) :
    a ≫ q ≫ basisGluedChartOver b = d ≫ r ≫ basisGluedChartOver c := by
  apply LocalDensityMass.AffineSchemeTest.hom_ext
  intro U _ _ z
  have hz : (z ≫ a) ≫ j = (z ≫ d) ≫ l := by
    simpa only [Category.assoc] using congrArg (fun v => z ≫ v) had
  have hv : ((z ≫ a) ≫ q) ≫ basisGluedChartOver b =
      ((z ≫ d) ≫ r) ≫ basisGluedChartOver c :=
    nativeAffinePresentations_overlap_eq j M i l (z ≫ a) (z ≫ d) hz b c q r hq hr
  calc
    z ≫ (a ≫ q ≫ basisGluedChartOver b) = ((z ≫ a) ≫ q) ≫ basisGluedChartOver b :=
      (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
    _ = ((z ≫ d) ≫ r) ≫ basisGluedChartOver c := hv
    _ = z ≫ (d ≫ r ≫ basisGluedChartOver c) :=
      (Category.assoc _ _ _).trans (Category.assoc _ _ _)


include hq hr in
/-- In particular the Over-pullback intersection has compatible classifiers. -/
theorem nativeAffinePresentations_pullback_eq :
    pullback.fst j l ≫ q ≫ basisGluedChartOver b =
      pullback.snd j l ≫ r ≫ basisGluedChartOver c :=
  nativeAffinePresentations_common_eq j M i l b c q r hq hr
    (pullback.fst j l) (pullback.snd j l) pullback.condition

include hq hr in
/-- The comparison also holds on an arbitrary common Scheme with its commuting square. -/
theorem nativeAffinePresentations_common_scheme_eq {Y : Scheme.{u}}
    (a : Y ⟶ (NaiveOrthogonal.affineTest (A := k) R).left)
    (d : Y ⟶ (NaiveOrthogonal.affineTest (A := k) S).left)
    (had : a ≫ j.left = d ≫ l.left) :
    a ≫ q.left ≫ basisGluedChart b = d ≫ r.left ≫ basisGluedChart c := by
  let Y' : Over (NaiveOrthogonal.Base (A := k)) :=
    Over.mk (a ≫ (NaiveOrthogonal.affineTest (A := k) R).hom)
  let aa : Y' ⟶ NaiveOrthogonal.affineTest (A := k) R := Over.homMk a rfl
  have hd : d ≫ (NaiveOrthogonal.affineTest (A := k) S).hom =
      a ≫ (NaiveOrthogonal.affineTest (A := k) R).hom := by
    rw [← l.w, ← j.w, ← Category.assoc, ← Category.assoc, had]
  let dd : Y' ⟶ NaiveOrthogonal.affineTest (A := k) S := Over.homMk d hd
  have hab : aa ≫ j = dd ≫ l := by
    apply Over.OverMorphism.ext
    exact had
  have hh := congrArg (fun v : Y' ⟶
      basisGluedOver (k := k) (V := V) (I := I) (J := J) => v.left)
    (nativeAffinePresentations_common_eq j M i l b c q r hq hr aa dd hab)
  change a ≫ q.left ≫ basisGluedChart b = d ≫ r.left ≫ basisGluedChart c at hh
  exact hh

include hq hr in
/-- Scheme-pullback chart intersections satisfy the gluing equation. -/
theorem nativeAffinePresentations_scheme_pullback_eq :
    pullback.fst j.left l.left ≫ q.left ≫ basisGluedChart b =
      pullback.snd j.left l.left ≫ r.left ≫ basisGluedChart c :=
  nativeAffinePresentations_common_scheme_eq j M i l b c q r hq hr
    (pullback.fst j.left l.left) (pullback.snd j.left l.left) pullback.condition

section Glue
variable (α : Type u) (Rα : α → CommAlgCat k)
  (jα : ∀ a, NaiveOrthogonal.affineTest (A := k) (Rα a) ⟶ X)
  (hjα : ∀ a, IsOpenImmersion (jα a).left)
  (joint : ∀ x : X.left, ∃ a, ∃ y, (jα a).left y = x)
  (bα : ∀ a, Basis (I ⊕ J) k V)
  (qα : ∀ a, NaiveOrthogonal.affineTest (A := k) (Rα a) ⟶ object k I J)
  (hqα : ∀ a, AffineUniversalPresentation (Rα a) (bα a)
    ((Scheme.Modules.pullback (jα a).left).obj M) (nativeAffineFamilyInclusion (jα a) M i) (qα a))

include hjα joint in
/-- The supplied affine open tests form a cover of the same base Scheme. -/
def nativeAffinePresentationCover : X.left.OpenCover := by
  letI : ∀ a, IsOpenImmersion (jα a).left := hjα
  exact OpenAtlasCartesian.chartCover (fun a => (NaiveOrthogonal.affineTest (A := k) (Rα a)).left)
    (fun a => (jα a).left) joint

include hqα in
/-- Local universal presentations glue to a Scheme map into the same old atlas. -/
def nativeAffineClassifyingMap : X.left ⟶ basisGlued (k := k) (V := V) (I := I) (J := J) :=
  (nativeAffinePresentationCover α Rα jα hjα joint).glueMorphisms
    (fun a => (qα a).left ≫ basisGluedChart (bα a))
    (fun a d => nativeAffinePresentations_scheme_pullback_eq (jα a) M i (jα d)
      (bα a) (bα d) (qα a) (qα d) (hqα a) (hqα d))

/-- Every local classifier is the restriction of this same glued Scheme map. -/
theorem nativeAffineClassifyingMap_restrict (a : α) :
    (jα a).left ≫ nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα =
      (qα a).left ≫ basisGluedChart (bα a) :=
  (nativeAffinePresentationCover α Rα jα hjα joint).ι_glueMorphisms _ _ a

/-- The glued arrow is unique among Scheme maps having these cover restrictions. -/
theorem nativeAffineClassifyingMap_unique
    (v : X.left ⟶ basisGlued (k := k) (V := V) (I := I) (J := J))
    (hv : ∀ a, (jα a).left ≫ v = (qα a).left ≫ basisGluedChart (bα a)) :
    v = nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα := by
  apply (nativeAffinePresentationCover α Rα jα hjα joint).hom_ext
  intro a
  exact (hv a).trans (nativeAffineClassifyingMap_restrict M i α Rα jα hjα joint bα qα hqα a).symm

/-- The glued Scheme arrow retains its Spec k structure morphism. -/
theorem nativeAffineClassifyingMap_base :
    nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα ≫
      basisGluedBase (k := k) (V := V) (I := I) (J := J) = X.hom := by
  apply (nativeAffinePresentationCover α Rα jα hjα joint).hom_ext
  intro a
  calc
    (jα a).left ≫ nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα ≫
        basisGluedBase = ((qα a).left ≫ basisGluedChart (bα a)) ≫ basisGluedBase := by
      rw [← Category.assoc, nativeAffineClassifyingMap_restrict M i α Rα jα hjα joint bα qα hqα a]
    _ = (NaiveOrthogonal.affineTest (A := k) (Rα a)).hom :=
      (qα a ≫ basisGluedChartOver (bα a)).w
    _ = (jα a).left ≫ X.hom := (jα a).w.symm

/-- The same glued classifier is an Over(Spec k) morphism. -/
def nativeAffineClassifyingOver : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J) :=
  Over.homMk (nativeAffineClassifyingMap M i α Rα jα hjα joint bα qα hqα)
    (nativeAffineClassifyingMap_base M i α Rα jα hjα joint bα qα hqα)

/-- Both the Over map and the entire Scheme map retain the local classifiers. -/
theorem nativeAffineClassifyingOver_restrict (a : α) :
    jα a ≫ nativeAffineClassifyingOver M i α Rα jα hjα joint bα qα hqα =
      qα a ≫ basisGluedChartOver (bα a) := by
  apply Over.OverMorphism.ext
  exact nativeAffineClassifyingMap_restrict M i α Rα jα hjα joint bα qα hqα a

end Glue

include b in
/-- The precise local SOURCE-frame condition supplies a global Over classifier and local diagrams. -/
theorem nativeFamily_exists_classifyingMap (hs : HasAffineSplitFrames I X M i) :
    ∃ v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J),
      ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c := by
  have hp : ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
      IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
        ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
          AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
            (nativeAffineFamilyInclusion a M i) q := by
    intro x
    obtain ⟨R,a,ha,hx,c,q,hq,_⟩ := nativeFamily_classification_at b M i hs x
    exact ⟨R,a,ha,hx,c,q,hq⟩
  choose R a ha hx c q hq using hp
  have joint : ∀ x : X.left, ∃ z, ∃ y, (a z).left y = x := fun x => ⟨x,hx x⟩
  refine ⟨nativeAffineClassifyingOver M i X.left R a ha joint c q hq, ?_⟩
  intro x
  exact ⟨R x,a x,ha x,hx x,c x,q x,hq x,
    nativeAffineClassifyingOver_restrict M i X.left R a ha joint c q hq x⟩

/-- Global maps are unique when they locally present the same family. -/
theorem nativeFamily_classifyingMap_unique
    (v w : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (hv : ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c)
    (hw : ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ w = q ≫ basisGluedChartOver c) : v = w := by
  choose R a ha hx c q hq hvr using hv
  choose S d hd hy e r hr hwr using hw
  have ja : ∀ x : X.left, ∃ z, ∃ y, (a z).left y = x := fun x => ⟨x,hx x⟩
  have jd : ∀ x : X.left, ∃ z, ∃ y, (d z).left y = x := fun x => ⟨x,hy x⟩
  let U := nativeAffinePresentationCover X.left R a ha ja
  let V := nativeAffinePresentationCover X.left S d hd jd
  apply Over.OverMorphism.ext
  apply U.hom_ext
  intro x
  apply Scheme.Cover.hom_ext (V.pullback₁ ((a x).left))
  intro y
  change pullback.fst (a x).left (d y).left ≫ ((a x).left ≫ v.left) =
    pullback.fst (a x).left (d y).left ≫ ((a x).left ≫ w.left)
  exact whole_square_map_eq (pullback.fst (a x).left (d y).left)
    (pullback.snd (a x).left (d y).left) (a x).left (d y).left v.left w.left
    ((q x).left ≫ basisGluedChart (c x)) ((r y).left ≫ basisGluedChart (e y))
    pullback.condition (congrArg (fun z => z.left) (hvr x))
    (congrArg (fun z => z.left) (hwr y))
    (nativeAffinePresentations_scheme_pullback_eq (a x) M i (d y)
      (c x) (e y) (q x) (r y) (hq x) (hr y))

include b in
/-- The precise local SOURCE-frame condition gives a UNIQUE global locally presented classifier. -/
theorem nativeFamily_existsUnique_classifyingMap (hs : HasAffineSplitFrames I X M i) :
    ∃! v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J),
      ∀ x : X.left, ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
        IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
          ∃ (c : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J),
            AffineUniversalPresentation R c ((Scheme.Modules.pullback a.left).obj M)
              (nativeAffineFamilyInclusion a M i) q ∧ a ≫ v = q ≫ basisGluedChartOver c := by
  obtain ⟨v,hv⟩ := nativeFamily_exists_classifyingMap M i b hs
  exact ⟨v,hv,fun w hw => nativeFamily_classifyingMap_unique M i w v hw hv⟩

end LocalDensityMass.SubspaceGraphChart
