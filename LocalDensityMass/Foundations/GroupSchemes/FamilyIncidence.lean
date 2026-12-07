import LocalDensityMass.Foundations.AffineGeometry.Morphisms.QuotientFamilyPresheaf
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidenceGlue

/-! Whole family incidence and the same old closed coefficient incidence. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory

/-- A monic whole inclusion makes a factor unique. -/
theorem wholeMono_factor_iff {C : Type*} [Category C] {M N E : C}
    (j : N ⟶ E) [Mono j] (i : M ⟶ E) :
    (∃! f : M ⟶ N, f ≫ j = i) ↔ ∃ f : M ⟶ N, f ≫ j = i := by
  constructor
  · rintro ⟨f,hf,_⟩; exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,hf,fun g hg => (cancel_mono j).mp (hg.trans hf.symm)⟩

/-- Whole comparisons transport existence of factor maps in both directions. -/
theorem wholeIso_factor_iff {C : Type*} [Category C] {M N G H E : C}
    (e : M ≅ G) (d : N ≅ H) (i : M ⟶ E) (j : N ⟶ E)
    (a : G ⟶ E) (b : H ⟶ E) (he : e.hom ≫ a = i) (hd : d.hom ≫ b = j) :
    (∃ f : M ⟶ N, f ≫ j = i) ↔ ∃ g : G ⟶ H, g ≫ b = a := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.inv ≫ f ≫ d.hom,?_⟩
    simp only [Category.assoc]
    rw [hd,hf,← he,Iso.inv_hom_id_assoc]
  · rintro ⟨g,hg⟩
    refine ⟨e.hom ≫ g ≫ d.inv,?_⟩
    simp only [Category.assoc]
    rw [wholeIso_inverse_inclusion d b j hd,hg,he]

/-- An explicitly supplied kernel represents whole factor maps. -/
theorem wholeKernel_factor_iff {C : Type*} [Category C] [HasZeroMorphisms C]
    {M N E Q : C} (j : N ⟶ E) (p : E ⟶ Q) (hj : j ≫ p = 0)
    (hk : IsLimit (KernelFork.ofι j hj)) (i : M ⟶ E) :
    (∃! f : M ⟶ N, f ≫ j = i) ↔ i ≫ p = 0 := by
  constructor
  · rintro ⟨f,hf,_⟩
    rw [← hf,Category.assoc,hj,comp_zero]
  · intro h
    let f := KernelFork.IsLimit.lift' hk i h
    refine ⟨f.val,f.property,?_⟩
    intro g hg
    exact Fork.IsLimit.hom_ext hk (hg.trans f.property.symm)

/-- Removing the same entire carrier normalization retains a factor triangle. -/
theorem wholeIso_factor_cancel {C : Type*} [Category C] {M N E D : C}
    (c : E ≅ D) (f : M ⟶ N) (i : M ⟶ E) (j : N ⟶ E)
    (h : f ≫ (j ≫ c.hom) = i ≫ c.hom) : f ≫ j = i := by
  apply (cancel_mono c.hom).mp
  simpa only [Category.assoc] using h

/-- Functoriality preserves the whole factor triangle through any carrier Iso. -/
theorem wholeFunctor_normalized_factor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {M N E : C} (f : M ⟶ N) (i : M ⟶ E) (j : N ⟶ E)
    (h : f ≫ j = i) {T : D} (c : F.obj E ≅ T) :
    F.map f ≫ (F.map j ≫ c.hom) = F.map i ≫ c.hom := by
  rw [← Category.assoc,← F.map_comp,h]

/-- A whole graph Iso proves Mono on the inclusion. -/
theorem wholeIso_source_mono {C : Type*} [Category C] {M G E : C}
    (d : M ≅ G) (j : M ⟶ E) (l : G ⟶ E) [Mono l]
    (hd : d.hom ≫ l = j) : Mono j := by
  rw [← hd]; infer_instance

/-- A whole factor is killed by the same target zero square. -/
theorem wholeFactor_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {M N E Q : C} (f : M ⟶ N) (i : M ⟶ E) (j : N ⟶ E) (p : E ⟶ Q)
    (hf : f ≫ j = i) (hj : j ≫ p = 0) : i ≫ p = 0 := by
  rw [← hf,Category.assoc,hj,comp_zero]

/-- An explicitly supplied cokernel represents whole receiving quotient maps. -/
theorem wholeCokernel_desc_iff_isColimit {C : Type*} [Category C] [HasZeroMorphisms C]
    {M E Q T : C} (i : M ⟶ E) (p : E ⟶ Q) (hi : i ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hi)) (r : E ⟶ T) :
    (∃! d : Q ⟶ T, p ≫ d = r) ↔ i ≫ r = 0 := by
  constructor
  · rintro ⟨d,hd,_⟩
    rw [← hd,← Category.assoc,hi,zero_comp]
  · intro h
    let d := CokernelCofork.IsColimit.desc' hc r h
    exact ⟨d.val,d.property,fun e he => Cofork.IsColimit.hom_ext hc (he.trans d.property.symm)⟩

/-- Quotient factor maps commute with functorial carrier normalization. -/
theorem wholeFunctor_normalized_quotient_factor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {E Q T : C} (p : E ⟶ Q) (r : E ⟶ T) (d : Q ⟶ T)
    (hd : p ≫ d = r) {E' : D} (c : F.obj E ≅ E') :
    (c.inv ≫ F.map p) ≫ F.map d = c.inv ≫ F.map r := by
  rw [Category.assoc,← F.map_comp,hd]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Injective scalar change preserves AND reflects the OLD mixed-rank finite equations. -/
theorem scalarGraph_incidence_change_iff (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) (a : R →ₐ[k] S) (ha : Function.Injective a)
    (A : Matrix J I R) (B : Matrix J' I' R) :
    scalarGraph b S (A.map a) ≤ scalarGraph c S (B.map a) ↔
      scalarGraph b R A ≤ scalarGraph c R B := by
  rw [← incidence_iff,← incidence_iff]
  have he := incidenceMatrix_map b c a A B
  constructor
  · intro h j i
    apply ha
    exact (congrArg (fun T : Matrix J' I S => T j i) he).trans
      ((h j i).trans (map_zero a).symm)
  · intro h j i
    exact (congrArg (fun T : Matrix J' I S => T j i) he).symm.trans
      (by change a (incidenceMatrix b c A B j i) = 0; rw [h,map_zero])

/-- Affine whole source presentations identify factors with OLD scalar incidence. -/
theorem affineUniversalPresentations_incidence_iff (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V)
    (M N : (Spec (CommRingCat.of R)).Modules)
    (i : M ⟶ carrierSheaf (k := k) (V := V) R)
    (j : N ⟶ carrierSheaf (k := k) (V := V) R)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (r : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I' J')
    (hq : AffineUniversalPresentation R b M i q)
    (hr : AffineUniversalPresentation R c N j r) :
    (∃! f : M ⟶ N, f ≫ j = i) ↔
      scalarGraph b (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) (coordinates q) ≤
        scalarGraph c (NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) R)) (coordinates r) := by
  obtain ⟨e,he⟩ := affineUniversalPresentation_graph R b M i q hq
  obtain ⟨d,hd⟩ := affineUniversalPresentation_graph R c N j r hr
  letI : Mono (graphSheafInclusion c R ((coordinates r).map (NaiveOrthogonal.affineGlobalEquiv (A := k) R))) :=
    mono_of_mono_fac (graphSheaf_retraction c R _)
  letI : Mono j := by rw [← hd]; infer_instance
  rw [wholeMono_factor_iff, wholeIso_factor_iff e d i j _ _ he hd,
    ← wholeMono_factor_iff,graphSheaf_incidence_lift_iff]
  exact scalarGraph_incidence_change_iff b c
    (NaiveOrthogonal.affineGlobalEquiv (A := k) R).toAlgHom
    (NaiveOrthogonal.affineGlobalEquiv (A := k) R).injective _ _

variable {X : Over (NaiveOrthogonal.Base (A := k))}
  (v : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
  (w : X ⟶ basisGluedOver (k := k) (V := V) (I := I') (J := J'))

/-- Every point admits an affine open on which both old classifiers factor through charts. -/
theorem nativePairAffineChart_exists (x : X.left) :
    ∃ (R : CommAlgCat k) (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X),
      IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
        ∃ (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)
          (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
          (r : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I' J'),
          a ≫ v = q ≫ basisGluedChartOver b ∧ a ≫ w = r ≫ basisGluedChartOver c := by
  obtain ⟨R,a,ha,hxa,b,q,hq,hv⟩ := nativeUniversal_locallyPresented v x
  obtain ⟨y,hy⟩ := hxa
  obtain ⟨c,z,hz⟩ := basisGluedChart_jointly_surjective (w.left (a.left y))
  obtain ⟨S,f,r,hf,hyf,hw⟩ := nativeAffineRefinement_of_test (a ≫ w)
    (CommAlgCat.of k (MvPolynomial (J' × I') k)) (basisGluedChartOver c)
    (basisGluedChart_open c) y ⟨z,hz⟩
  letI := ha
  letI := hf
  refine ⟨S,f ≫ a,?_,?_,b,c,f ≫ q,r,?_,?_⟩
  · change IsOpenImmersion (f.left ≫ a.left); infer_instance
  · obtain ⟨t,ht⟩ := hyf
    exact ⟨t,(congrArg a.left ht).trans hy⟩
  · rw [Category.assoc,hv,← Category.assoc]
  · exact (Category.assoc f a w).trans hw

/-- Simultaneous affine chart factorizations supply an open cover on every base. -/
theorem nativePairAffineCover_exists :
    ∃ (α : Type u) (R : α → CommAlgCat k)
      (a : ∀ t, NaiveOrthogonal.affineTest (A := k) (R t) ⟶ X)
      (b : α → Basis (I ⊕ J) k V) (c : α → Basis (I' ⊕ J') k V)
      (q : ∀ t, NaiveOrthogonal.affineTest (A := k) (R t) ⟶ object k I J)
      (r : ∀ t, NaiveOrthogonal.affineTest (A := k) (R t) ⟶ object k I' J'),
      (∀ t, IsOpenImmersion (a t).left) ∧
      (∀ x : X.left, ∃ t, ∃ y, (a t).left y = x) ∧
      (∀ t, a t ≫ v = q t ≫ basisGluedChartOver (b t)) ∧
      (∀ t, a t ≫ w = r t ≫ basisGluedChartOver (c t)) := by
  choose R a ha hx b c q r hv hw using nativePairAffineChart_exists v w
  refine ⟨X.left,R,a,b,c,q,r,ha,?_,hv,hw⟩
  intro x
  obtain ⟨y,hy⟩ := hx x
  exact ⟨x,y,hy⟩

/-- A chart factorization presents the source under every affine test. -/
theorem nativeLocallyPresented_affine_factor (M : X.left.Modules)
    (i : M ⟶ nativeFamilyCarrier (V := V) X) (hv : LocallyPresented v M i)
    (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X)
    (b : Basis (I ⊕ J) k V) (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (h : a ≫ v = q ≫ basisGluedChartOver b) :
    AffineUniversalPresentation R b ((Scheme.Modules.pullback a.left).obj M)
      (nativeAffineFamilyInclusion a M i) q :=
  affineUniversalPresentation_iso_transport R b _ _ _ _
    ((Scheme.Modules.pullback a.left).mapIso (nativeGlobalSourceIso v M i hv))
    (wholeIso_normalized_source_triangle (Scheme.Modules.pullback a.left)
      (nativeGlobalSourceIso v M i hv) i (nativeUniversalInclusion v)
      (nativeGlobalSourceIso_hom_inclusion v M i hv) (nativeAffineCarrierIso (V := V) a))
    q (nativeUniversalInclusion_presentation v a b q h)

/-- The product of two chart factors is the same whole pair classifier. -/
theorem nativePair_chart_triangle (a : NaiveOrthogonal.affineTest (A := k) R ⟶ X)
    (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (r : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I' J')
    (hv : a ≫ v = q ≫ basisGluedChartOver b)
    (hw : a ≫ w = r ≫ basisGluedChartOver c) :
    lift q r ≫ incidenceChartMap (b,c) = a ≫ lift v w := by
  rw [incidenceChartMap,lift_map,comp_lift,hv,hw]

omit v w in
/-- Whole affine pair incidence is exactly a unique lift to the same OLD closed scheme. -/
theorem affineUniversalPresentations_closed_incidence_iff (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) (M N : (Spec (CommRingCat.of R)).Modules)
    (i : M ⟶ carrierSheaf (k := k) (V := V) R)
    (j : N ⟶ carrierSheaf (k := k) (V := V) R)
    (q : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I J)
    (r : NaiveOrthogonal.affineTest (A := k) R ⟶ object k I' J')
    (hq : AffineUniversalPresentation R b M i q)
    (hr : AffineUniversalPresentation R c N j r) :
    (∃! z : NaiveOrthogonal.affineTest (A := k) R ⟶
      incidenceGluedOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J'),
      z ≫ incidenceGluedInclusionOver = lift q r ≫ incidenceChartMap (b,c)) ↔
        ∃! f : M ⟶ N, f ≫ j = i := by
  rw [incidenceGlued_lift_iff]
  simpa only [lift_fst,lift_snd] using
    (affineUniversalPresentations_incidence_iff b c M N i j q r hq hr).symm

/-- On every base, source incidence is exactly the OLD global closed pair condition.
Only the target kernel is supplied. No receiving exactness or chart premise is needed. -/
theorem nativeLocallyPresented_incidence_iff
    (M N Q : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := V) X)
    (j : N ⟶ nativeFamilyCarrier (V := V) X)
    (π : nativeFamilyCarrier (V := V) X ⟶ Q) (hj : j ≫ π = 0)
    (hk : IsLimit (KernelFork.ofι j hj))
    (hv : LocallyPresented v M i) (hw : LocallyPresented w N j) :
    (∃! z : X ⟶ incidenceGluedOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J'),
      z ≫ incidenceGluedInclusionOver = lift v w) ↔
        ∃! f : M ⟶ N, f ≫ j = i := by
  obtain ⟨α,R,a,b,c,q,r,ha,joint,hav,haw⟩ := nativePairAffineCover_exists v w
  letI : ∀ t, IsOpenImmersion (a t).left := ha
  let C : X.left.OpenCover := OpenAtlasCartesian.chartCover
    (fun t => (NaiveOrthogonal.affineTest (A := k) (R t)).left) (fun t => (a t).left) joint
  letI := incidenceGluedInclusionOver_mono (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J')
  have hp (t : α) := nativePair_chart_triangle v w (a t) (b t) (c t) (q t) (r t) (hav t) (haw t)
  have hq (t : α) := nativeLocallyPresented_affine_factor v M i hv (a t) (b t) (q t) (hav t)
  have hr (t : α) := nativeLocallyPresented_affine_factor w N j hw (a t) (c t) (r t) (haw t)
  constructor
  · rintro ⟨z,hz,_⟩
    apply (wholeKernel_factor_iff j π hj hk i).mpr
    apply nativeOpenCover_hom_ext C
    intro t
    change α at t
    change (Scheme.Modules.pullback (a t).left).map (i ≫ π) =
      (Scheme.Modules.pullback (a t).left).map 0
    let P := Scheme.Modules.pullback (a t).left
    letI : P.IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction (a t).left).isLeftAdjoint
    letI : P.PreservesZeroMorphisms := inferInstance
    have heq : (a t ≫ z) ≫ incidenceGluedInclusionOver =
        lift (q t) (r t) ≫ incidenceChartMap (b t,c t) := by
      rw [Category.assoc,hz,← hp t]
    have hlocal := (affineUniversalPresentations_closed_incidence_iff (b t) (c t) _ _ _ _
      (q t) (r t) (hq t) (hr t)).mp
        ⟨a t ≫ z,heq,fun z' hz' => (cancel_mono incidenceGluedInclusionOver).mp (hz'.trans heq.symm)⟩
    obtain ⟨f,hf,_⟩ := hlocal
    have hf' : f ≫ P.map j = P.map i :=
      wholeIso_factor_cancel (nativeAffineCarrierIso (V := V) (a t)) f (P.map i) (P.map j) hf
    change P.map (i ≫ π) = P.map 0
    exact (P.map_comp i π).trans
      ((wholeFactor_zero f (P.map i) (P.map j) (P.map π) hf'
        (wholeFunctor_map_zero_square P j π hj)).trans (P.map_zero _ _).symm)
  · rintro ⟨f,hf,_⟩
    let inc := incidenceGluedInclusionOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J')
    letI : Mono inc.left := incidenceGluedInclusion_mono
    obtain ⟨z,hz,hu⟩ := OrbitAtlasRelation.factor_of_cover inc.left (lift v w).left C (fun t => by
      change α at t
      have hf' : (Scheme.Modules.pullback (a t).left).map f ≫ nativeAffineFamilyInclusion (a t) N j =
          nativeAffineFamilyInclusion (a t) M i := by
        exact wholeFunctor_normalized_factor (Scheme.Modules.pullback (a t).left) f i j hf
          (nativeAffineCarrierIso (V := V) (a t))
      letI : Mono (nativeAffineFamilyInclusion (a t) N j) := by
        obtain ⟨d,hd⟩ := affineUniversalPresentation_graph (R t) (c t) _ _ (r t) (hr t)
        letI : Mono (graphSheafInclusion (c t) (R t)
          ((coordinates (r t)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) (R t)))) :=
          mono_of_mono_fac (graphSheaf_retraction (c t) (R t) _)
        exact wholeIso_source_mono d _ _ hd
      obtain ⟨l,hl,_⟩ := (affineUniversalPresentations_closed_incidence_iff (b t) (c t) _ _ _ _
        (q t) (r t) (hq t) (hr t)).mpr
          ⟨(Scheme.Modules.pullback (a t).left).map f,hf',fun g hg =>
            (cancel_mono (nativeAffineFamilyInclusion (a t) N j)).mp (hg.trans hf'.symm)⟩
      refine ⟨l.left,?_⟩
      exact congrArg (fun z => z.left) (hl.trans (hp t)))
    let zz : X ⟶ incidenceGluedOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J') :=
      Over.homMk z (by rw [← inc.w,← Category.assoc,hz,(lift v w).w])
    have hzz : zz ≫ inc = lift v w := Over.OverMorphism.ext hz
    exact ⟨zz,hzz,fun l hl => (cancel_mono inc).mp (hl.trans hzz.symm)⟩

omit v w in
/-- Incidence is a UNIQUE whole map between the source objects. -/
def QuotientFamilyIncidence (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) : Prop :=
  ∃! f : quotientFamilySource F ⟶ quotientFamilySource G,
    f ≫ quotientFamilyInclusion G = quotientFamilyInclusion F

omit v w in
/-- Whole source AND quotient family equivalences preserve incidence. -/
theorem nativeQuotientFamilyIncidence_congr
    (F F' : FramedQuotientFamily (V := V) J X)
    (G G' : FramedQuotientFamily (V := V) J' X)
    (hF : QuotientFamilySame F F') (hG : QuotientFamilySame G G') :
    QuotientFamilyIncidence F G ↔ QuotientFamilyIncidence F' G' := by
  obtain ⟨e,he,d,hd⟩ := hF
  obtain ⟨a,ha,c,hc⟩ := hG
  letI := quotientFamilyMono G
  letI := quotientFamilyMono G'
  change (∃! f, f ≫ quotientFamilyInclusion G = quotientFamilyInclusion F) ↔
    ∃! f, f ≫ quotientFamilyInclusion G' = quotientFamilyInclusion F'
  rw [wholeMono_factor_iff,wholeMono_factor_iff]
  exact wholeIso_factor_iff e a _ _ _ _ he ha

omit v w in
/-- Family DATA has incidence IFF its derived classifiers lift to same OLD closed incidence. -/
theorem nativeQuotientFamilies_incidence_iff (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) :
    (∃! z : X ⟶ incidenceGluedOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J'),
      z ≫ incidenceGluedInclusionOver =
        lift (nativeQuotientFamilyClassifier b F) (nativeQuotientFamilyClassifier c G)) ↔
          QuotientFamilyIncidence F G :=
  nativeLocallyPresented_incidence_iff _ _ _ _ _ _ _ _ (quotientFamilyZero G)
    (quotientFamilyIsKernel c G) (nativeQuotientFamilyClassifier_presented b F)
    (nativeQuotientFamilyClassifier_presented c G)

omit v w in
/-- Incidence is the whole mixed inclusion/projection zero equation, with exactness derived. -/
theorem nativeQuotientFamilyIncidence_zero_iff (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) :
    QuotientFamilyIncidence F G ↔ quotientFamilyInclusion F ≫ quotientFamilyProjection G = 0 :=
  wholeKernel_factor_iff _ _ (quotientFamilyZero G) (quotientFamilyIsKernel c G) _

omit v w in
/-- The receiving incidence map is the pulled map; receiving Mono is proved. -/
theorem nativeQuotientFamilyIncidence_pullback (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) (h : QuotientFamilyIncidence F G) :
    QuotientFamilyIncidence (nativeQuotientFamilyPullback b f F)
      (nativeQuotientFamilyPullback c f G) := by
  obtain ⟨g,hg,_⟩ := h
  letI := quotientFamilyMono (nativeQuotientFamilyPullback c f G)
  apply (wholeMono_factor_iff (quotientFamilyInclusion (nativeQuotientFamilyPullback c f G)) _).mpr
  exact ⟨(Scheme.Modules.pullback f.left).map g,
    wholeFunctor_normalized_factor (Scheme.Modules.pullback f.left) g _ _ hg
      (canonicalCarrierSheafTestChangeIso (V := V) f)⟩

omit v w in
/-- Incidence descends through the TWO explicit family setoids, without a global instance. -/
def QuotientClassIncidence (q : QuotientFamilyClass (V := V) J X)
    (r : QuotientFamilyClass (V := V) J' X) : Prop :=
  Quotient.liftOn₂' q r QuotientFamilyIncidence
    (fun F G F' G' hF hG => propext (nativeQuotientFamilyIncidence_congr F F' G G' hF hG))

omit v w in
/-- The OLD whole closed incidence represents the incidence predicate on family classes. -/
theorem nativeQuotientClasses_incidence_iff (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) (q : QuotientFamilyClass (V := V) J X)
    (r : QuotientFamilyClass (V := V) J' X) :
    (∃! z : X ⟶ incidenceGluedOver (k := k) (V := V) (I := I) (J := J) (I' := I') (J' := J'),
      z ≫ incidenceGluedInclusionOver =
        lift (nativeQuotientFamilyClassEquiv b q) (nativeQuotientFamilyClassEquiv c r)) ↔
          QuotientClassIncidence q r := by
  induction q using Quotient.ind with
  | _ F =>
    induction r using Quotient.ind with
    | _ G => exact nativeQuotientFamilies_incidence_iff b c F G

omit v w in
/-- Every scheme test preserves class incidence through the family pullbacks. -/
theorem nativeQuotientClassIncidence_pullback (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X)
    (q : QuotientFamilyClass (V := V) J X) (r : QuotientFamilyClass (V := V) J' X)
    (h : QuotientClassIncidence q r) :
    QuotientClassIncidence (nativeQuotientFamilyClassPullback b f q)
      (nativeQuotientFamilyClassPullback c f r) := by
  induction q using Quotient.ind with
  | _ F =>
    induction r using Quotient.ind with
    | _ G => exact nativeQuotientFamilyIncidence_pullback b c f F G h

omit v w in
/-- Cokernels give the UNIQUE whole quotient map for incidence. -/
theorem nativeQuotientFamilyIncidence_quotient_iff (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) :
    QuotientFamilyIncidence F G ↔
      ∃! d : quotientFamilyQuotient F ⟶ quotientFamilyQuotient G,
        quotientFamilyProjection F ≫ d = quotientFamilyProjection G :=
  (nativeQuotientFamilyIncidence_zero_iff c F G).trans
    (wholeCokernel_desc_iff_isColimit _ _ (quotientFamilyZero F) (quotientFamilyIsCokernel F) _).symm

omit v w in
/-- Incidence retains both whole source and quotient maps with both carrier triangles. -/
theorem nativeQuotientFamilyIncidence_maps_iff (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) :
    QuotientFamilyIncidence F G ↔
      ∃! p : (quotientFamilySource F ⟶ quotientFamilySource G) ×
        (quotientFamilyQuotient F ⟶ quotientFamilyQuotient G),
        p.1 ≫ quotientFamilyInclusion G = quotientFamilyInclusion F ∧
          quotientFamilyProjection F ≫ p.2 = quotientFamilyProjection G := by
  constructor
  · intro h
    obtain ⟨d,hd,hdu⟩ := (nativeQuotientFamilyIncidence_quotient_iff c F G).mp h
    obtain ⟨f,hf,hu⟩ := h
    exact ⟨(f,d),⟨hf,hd⟩,fun p hp => Prod.ext (hu p.1 hp.1) (hdu p.2 hp.2)⟩
  · rintro ⟨p,hp,_⟩
    letI := quotientFamilyMono G
    exact ⟨p.1,hp.1,fun f hf => (cancel_mono (quotientFamilyInclusion G)).mp (hf.trans hp.1.symm)⟩

omit v w in
/-- The chosen pair consists of entire source and quotient morphisms. -/
def nativeQuotientFamilyIncidenceMaps (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) (h : QuotientFamilyIncidence F G) :
    (quotientFamilySource F ⟶ quotientFamilySource G) ×
      (quotientFamilyQuotient F ⟶ quotientFamilyQuotient G) :=
  ((nativeQuotientFamilyIncidence_maps_iff c F G).mp h).choose

omit v w in
/-- Both chosen incidence maps satisfy the whole carrier triangles. -/
theorem nativeQuotientFamilyIncidenceMaps_triangles (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) (h : QuotientFamilyIncidence F G) :
    (nativeQuotientFamilyIncidenceMaps c F G h).1 ≫ quotientFamilyInclusion G = quotientFamilyInclusion F ∧
      quotientFamilyProjection F ≫ (nativeQuotientFamilyIncidenceMaps c F G h).2 = quotientFamilyProjection G :=
  ((nativeQuotientFamilyIncidence_maps_iff c F G).mp h).choose_spec.1

omit v w in
/-- The whole two-triangle condition uniquely determines both maps. -/
theorem nativeQuotientFamilyIncidenceMaps_unique (c : Basis (I' ⊕ J') k V)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) (h : QuotientFamilyIncidence F G)
    (p : (quotientFamilySource F ⟶ quotientFamilySource G) ×
      (quotientFamilyQuotient F ⟶ quotientFamilyQuotient G))
    (hp : p.1 ≫ quotientFamilyInclusion G = quotientFamilyInclusion F ∧
      quotientFamilyProjection F ≫ p.2 = quotientFamilyProjection G) :
    p = nativeQuotientFamilyIncidenceMaps c F G h :=
  ((nativeQuotientFamilyIncidence_maps_iff c F G).mp h).choose_spec.2 p hp

omit v w in
/-- Tests pull both chosen whole incidence maps literally, with no receiving premises. -/
theorem nativeQuotientFamilyIncidenceMaps_pullback (b : Basis (I ⊕ J) k V)
    (c : Basis (I' ⊕ J') k V) {Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X)
    (F : FramedQuotientFamily (V := V) J X)
    (G : FramedQuotientFamily (V := V) J' X) (h : QuotientFamilyIncidence F G) :
    nativeQuotientFamilyIncidenceMaps c (nativeQuotientFamilyPullback b f F)
      (nativeQuotientFamilyPullback c f G) (nativeQuotientFamilyIncidence_pullback b c f F G h) =
      ((Scheme.Modules.pullback f.left).map (nativeQuotientFamilyIncidenceMaps c F G h).1,
        (Scheme.Modules.pullback f.left).map (nativeQuotientFamilyIncidenceMaps c F G h).2) := by
  apply Eq.symm
  apply nativeQuotientFamilyIncidenceMaps_unique c (nativeQuotientFamilyPullback b f F)
    (nativeQuotientFamilyPullback c f G) (nativeQuotientFamilyIncidence_pullback b c f F G h)
  have ht := nativeQuotientFamilyIncidenceMaps_triangles c F G h
  exact ⟨wholeFunctor_normalized_factor (Scheme.Modules.pullback f.left) _ _ _ ht.1
      (canonicalCarrierSheafTestChangeIso (V := V) f),
    wholeFunctor_normalized_quotient_factor (Scheme.Modules.pullback f.left) _ _ _ ht.2
      (canonicalCarrierSheafTestChangeIso (V := V) f)⟩

end LocalDensityMass.SubspaceGraphChart
