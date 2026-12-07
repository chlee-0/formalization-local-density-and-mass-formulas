import LocalDensityMass.Foundations.FlagVarieties.Families.QuotientFamilyPresheaf
import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlag
import LocalDensityMass.Foundations.GroupSchemes.FamilyIncidence

/-! Whole family incidence and same finite flag classification criterion. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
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

open SubspaceGraphChart Module
variable (W U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)) {X Y : Over (NaiveOrthogonal.Base (A := K))}
  (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (c : Basis ((Fin (Module.finrank K U)) ⊕ (Fin (Module.finrank K (complement U)))) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (𝓕 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X)
  (𝓖 : FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement U))) X)

/-- Every pair of ranks: closed incidence IFF a UNIQUE whole map. -/
theorem quotientFieldPairIncidence_lift_iff :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (nativeQuotientFamilyClassifier b 𝓕) (nativeQuotientFamilyClassifier c 𝓖)) ↔
          QuotientFamilyIncidence 𝓕 𝓖 :=
  nativeQuotientFamilies_incidence_iff b c 𝓕 𝓖

/-- Both whole source and quotient maps, with both carrier triangles, characterize incidence. -/
theorem quotientFieldPairIncidence_maps_iff :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (nativeQuotientFamilyClassifier b 𝓕) (nativeQuotientFamilyClassifier c 𝓖)) ↔
      ∃! p : (quotientFamilySource 𝓕 ⟶ quotientFamilySource 𝓖) ×
        (quotientFamilyQuotient 𝓕 ⟶ quotientFamilyQuotient 𝓖),
        p.1 ≫ quotientFamilyInclusion 𝓖 = quotientFamilyInclusion 𝓕 ∧
          quotientFamilyProjection 𝓕 ≫ p.2 = quotientFamilyProjection 𝓖 :=
  (nativeQuotientFamilies_incidence_iff b c 𝓕 𝓖).trans
    (nativeQuotientFamilyIncidence_maps_iff c 𝓕 𝓖)

/-- The same closed incidence is the entire mixed zero square. -/
theorem quotientFieldPairIncidence_zero_iff :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (nativeQuotientFamilyClassifier b 𝓕) (nativeQuotientFamilyClassifier c 𝓖)) ↔
      quotientFamilyInclusion 𝓕 ≫ quotientFamilyProjection 𝓖 = 0 :=
  (nativeQuotientFamilies_incidence_iff b c 𝓕 𝓖).trans
    (nativeQuotientFamilyIncidence_zero_iff c 𝓕 𝓖)

/-- Every Scheme test preserves incidence, with receiving properties PROVED. -/
theorem quotientFieldPairIncidence_pullback (f : Y ⟶ X)
    (h : QuotientFamilyIncidence 𝓕 𝓖) :
    QuotientFamilyIncidence (nativeQuotientFamilyPullback b f 𝓕)
      (nativeQuotientFamilyPullback c f 𝓖) :=
  nativeQuotientFamilyIncidence_pullback b c f 𝓕 𝓖 h

/-- Tests pull both whole chosen maps in the same context, literally. -/
theorem quotientFieldPairIncidenceMaps_pullback (f : Y ⟶ X)
    (h : QuotientFamilyIncidence 𝓕 𝓖) :
    nativeQuotientFamilyIncidenceMaps c (nativeQuotientFamilyPullback b f 𝓕)
      (nativeQuotientFamilyPullback c f 𝓖) (nativeQuotientFamilyIncidence_pullback b c f 𝓕 𝓖 h) =
      ((Scheme.Modules.pullback f.left).map (nativeQuotientFamilyIncidenceMaps c 𝓕 𝓖 h).1,
        (Scheme.Modules.pullback f.left).map (nativeQuotientFamilyIncidenceMaps c 𝓕 𝓖 h).2) :=
  nativeQuotientFamilyIncidenceMaps_pullback b c f 𝓕 𝓖 h

/-- The same whole closed incidence represents the incidence on family CLASSES. -/
theorem quotientFieldPairClasses_incidence_iff
    (q : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X)
    (r : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement U))) X) :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (nativeQuotientFamilyClassEquiv b q) (nativeQuotientFamilyClassEquiv c r)) ↔
      QuotientClassIncidence q r :=
  nativeQuotientClasses_incidence_iff b c q r

/-- Receiving class incidence uses family pullback, with no receiving premise. -/
theorem quotientFieldPairClasses_pullback (f : Y ⟶ X)
    (q : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement W))) X)
    (r : QuotientFamilyClass (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (Fin (Module.finrank K (complement U))) X)
    (h : QuotientClassIncidence q r) :
    QuotientClassIncidence (nativeQuotientFamilyClassPullback b f q)
      (nativeQuotientFamilyClassPullback c f r) :=
  nativeQuotientClassIncidence_pullback b c f q r h

/-- Both classifiers admit simultaneous affine chart factorizations at every point. -/
theorem quotientFieldPairAffineChart_exists
    (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K U))) (J := (Fin (Module.finrank K (complement U))))) (x : X.left) :
    ∃ (R : CommAlgCat K) (a : NaiveOrthogonal.affineTest (A := K) R ⟶ X),
      IsOpenImmersion a.left ∧ x ∈ Set.range a.left ∧
        ∃ (b : Basis ((Fin (Module.finrank K W)) ⊕ (Fin (Module.finrank K (complement W)))) K (L.quotientFieldBorelLineIndex D m hm K → K)) (c : Basis ((Fin (Module.finrank K U)) ⊕ (Fin (Module.finrank K (complement U)))) K (L.quotientFieldBorelLineIndex D m hm K → K))
          (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
          (r : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K U)) (Fin (Module.finrank K (complement U)))),
          a ≫ v = q ≫ basisGluedChartOver b ∧ a ≫ w = r ≫ basisGluedChartOver c :=
  nativePairAffineChart_exists v w x

/-- Local presentations of TWO ranks compare maps with OLD closed incidence. -/
theorem quotientFieldAffinePairIncidence_iff (R : CommAlgCat K)
    (M N : (Spec (CommRingCat.of R)).Modules)
    (i : M ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
    (j : N ⟶ carrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) R)
    (q : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W))))
    (r : NaiveOrthogonal.affineTest (A := K) R ⟶ object K (Fin (Module.finrank K U)) (Fin (Module.finrank K (complement U))))
    (hq : AffineUniversalPresentation R b M i q) (hr : AffineUniversalPresentation R c N j r) :
    (∃! z : NaiveOrthogonal.affineTest (A := K) R ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift q r ≫ incidenceChartMap (b,c)) ↔ ∃! f : M ⟶ N, f ≫ j = i :=
  affineUniversalPresentations_closed_incidence_iff b c M N i j q r hq hr

/-- The supplied cokernel proves the whole kernel needed for arbitrary-base incidence. -/
theorem quotientFieldPresentedPairIncidence_iff
    (v : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K W))) (J := (Fin (Module.finrank K (complement W)))))
    (w : X ⟶ basisGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := (Fin (Module.finrank K U))) (J := (Fin (Module.finrank K (complement U)))))
    (M N Q : X.left.Modules) (i : M ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X)
    (j : N ⟶ nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X) (π : nativeFamilyCarrier (V := (L.quotientFieldBorelLineIndex D m hm K → K)) X ⟶ Q)
    (hj : j ≫ π = 0) (hc : IsColimit (CokernelCofork.ofπ π hj))
    (hv : LocallyPresented v M i) (hw : LocallyPresented w N j) :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U = lift v w) ↔
        ∃! f : M ⟶ N, f ≫ j = i :=
  nativeLocallyPresented_incidence_iff v w M N Q i j π hj
    (nativeGlobalFamilyKernel w N j hw π hj hc) hv hw

variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (Fs : ∀ t : Fin s.length, FramedQuotientFamily (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (Fin (Module.finrank K (complement (s.get t)))) X)

/-- The product of classifiers of every family at its list-stage rank. -/
def quotientFieldFiniteFamilyClassifiers :
    X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s :=
  Pi.lift (fun t => nativeQuotientFamilyClassifier (bs t) (Fs t))

/-- Same old finite flag Scheme classifies family incidences, including empty lists. -/
theorem quotientFieldFiniteFamilyIncidence_lift_iff :
    (∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
        L.quotientFieldFiniteFamilyClassifiers D m hm K s bs Fs) ↔
      ∀ ij : L.quotientFieldFiniteFlagPair D m hm K s,
        QuotientFamilyIncidence (Fs ij.val.1) (Fs ij.val.2) := by
  rw [L.quotientFieldFiniteFlag_lift_iff D m hm K s]
  apply forall_congr'
  intro ij
  have he : L.quotientFieldFiniteFamilyClassifiers D m hm K s bs Fs ≫
      L.quotientFieldFiniteFlagEvaluation D m hm K s ij =
      lift (nativeQuotientFamilyClassifier (bs ij.val.1) (Fs ij.val.1))
        (nativeQuotientFamilyClassifier (bs ij.val.2) (Fs ij.val.2)) := by
    simp only [quotientFieldFiniteFamilyClassifiers,
      quotientFieldFiniteFlagEvaluation,comp_lift,Pi.lift_comp_π]
  rw [he]
  exact nativeQuotientFamilies_incidence_iff (bs ij.val.1) (bs ij.val.2) (Fs ij.val.1) (Fs ij.val.2)

/-- All stage triangles are equivalent to the whole product classifier triangle. -/
theorem quotientFieldFiniteFamily_triangles_iff
    (z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
        L.quotientFieldFiniteFamilyClassifiers D m hm K s bs Fs ↔
      ∀ t, z ≫ L.quotientFieldFiniteFlagProjection D m hm K s t =
        nativeQuotientFamilyClassifier (bs t) (Fs t) := by
  constructor
  · intro hz t
    change (z ≫ L.quotientFieldFiniteFlagInclusion D m hm K s) ≫ Pi.π _ t = _
    rw [hz,quotientFieldFiniteFamilyClassifiers,Pi.lift_comp_π]
  · intro ht
    apply Pi.hom_ext
    intro t
    rw [quotientFieldFiniteFamilyClassifiers,Pi.lift_comp_π]
    exact ht t

/-- A UNIQUE map to same OLD finite flag Scheme, with every exact stage classifier, IFF incidence. -/
theorem quotientFieldFiniteFamilyIncidence_components_iff :
    (∃! z : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      ∀ t, z ≫ L.quotientFieldFiniteFlagProjection D m hm K s t =
        nativeQuotientFamilyClassifier (bs t) (Fs t)) ↔
      ∀ ij : L.quotientFieldFiniteFlagPair D m hm K s,
        QuotientFamilyIncidence (Fs ij.val.1) (Fs ij.val.2) := by
  rw [← L.quotientFieldFiniteFamilyIncidence_lift_iff D m hm K s bs Fs]
  constructor
  · rintro ⟨z,hz,hu⟩
    exact ⟨z,(L.quotientFieldFiniteFamily_triangles_iff D m hm K s bs Fs z).mpr hz,
      fun w hw => hu w ((L.quotientFieldFiniteFamily_triangles_iff D m hm K s bs Fs w).mp hw)⟩
  · rintro ⟨z,hz,hu⟩
    exact ⟨z,(L.quotientFieldFiniteFamily_triangles_iff D m hm K s bs Fs z).mp hz,
      fun w hw => hu w ((L.quotientFieldFiniteFamily_triangles_iff D m hm K s bs Fs w).mpr hw)⟩

/-- Both chosen maps on EACH diagonal stage are the identities. -/
theorem quotientFieldFiniteFamilyIncidenceMaps_id
    (h : ∀ ij : L.quotientFieldFiniteFlagPair D m hm K s,
      QuotientFamilyIncidence (Fs ij.val.1) (Fs ij.val.2)) (i : Fin s.length) :
    nativeQuotientFamilyIncidenceMaps (bs i) (Fs i) (Fs i) (h ⟨(i,i),le_rfl⟩) = (𝟙 _,𝟙 _) := by
  apply Eq.symm
  apply nativeQuotientFamilyIncidenceMaps_unique (bs i) (Fs i) (Fs i) (h ⟨(i,i),le_rfl⟩)
  exact ⟨Category.id_comp _,Category.comp_id _⟩

/-- Both whole source and quotient incidence maps compose on every triple of stages. -/
theorem quotientFieldFiniteFamilyIncidenceMaps_comp
    (h : ∀ ij : L.quotientFieldFiniteFlagPair D m hm K s,
      QuotientFamilyIncidence (Fs ij.val.1) (Fs ij.val.2))
    (i j k : Fin s.length) (hij : i ≤ j) (hjk : j ≤ k) :
    let f := nativeQuotientFamilyIncidenceMaps (bs j) (Fs i) (Fs j) (h ⟨(i,j),hij⟩)
    let g := nativeQuotientFamilyIncidenceMaps (bs k) (Fs j) (Fs k) (h ⟨(j,k),hjk⟩)
    nativeQuotientFamilyIncidenceMaps (bs k) (Fs i) (Fs k) (h ⟨(i,k),hij.trans hjk⟩) =
      (f.1 ≫ g.1,f.2 ≫ g.2) := by
  dsimp only
  apply Eq.symm
  apply nativeQuotientFamilyIncidenceMaps_unique (bs k) (Fs i) (Fs k) (h ⟨(i,k),hij.trans hjk⟩)
  have hf := nativeQuotientFamilyIncidenceMaps_triangles (bs j) (Fs i) (Fs j) (h ⟨(i,j),hij⟩)
  have hg := nativeQuotientFamilyIncidenceMaps_triangles (bs k) (Fs j) (Fs k) (h ⟨(j,k),hjk⟩)
  exact ⟨by rw [Category.assoc,hg.1,hf.1],by rw [← Category.assoc,hf.2,hg.2]⟩

end LocalDensityMass.BasedLattice
