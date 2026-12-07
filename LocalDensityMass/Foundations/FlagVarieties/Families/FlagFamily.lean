import LocalDensityMass.Foundations.FlagVarieties.Families.FamilyIncidence

/-! Finite flag families and their natural representation by the L.quotientFieldFlagSame D m hm K s old flag scheme. -/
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

open SubspaceGraphChart Module Opposite
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {X Y Z : Over (NaiveOrthogonal.Base (A := K))}

/-- Stage families and all ordered incidences. No classifier or universal Iso field. -/
def quotientFieldFlagFamily :=
  { Fs : ∀ t : Fin s.length, FramedQuotientFamily
      (V := (L.quotientFieldBorelLineIndex D m hm K → K))
      (Fin (Module.finrank K (complement (s.get t)))) X //
    ∀ ij : L.quotientFieldFiniteFlagPair D m hm K s,
      QuotientFamilyIncidence (Fs ij.val.1) (Fs ij.val.2) }

/-- The raw stage family, including whole objects/maps and supplied cokernel. -/
abbrev quotientFieldFlagStage (F : L.quotientFieldFlagFamily D m hm K s (X := X)) (t : Fin s.length) := F.val t

/-- Every required ordered incidence belongs to the data. -/
theorem quotientFieldFlagIncidence (F : L.quotientFieldFlagFamily D m hm K s (X := X))
    (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    QuotientFamilyIncidence (F.val ij.val.1) (F.val ij.val.2) := F.property ij

/-- Equivalence retains whole source AND quotient Isos and both carrier triangles at every stage. -/
def quotientFieldFlagSame (F G : L.quotientFieldFlagFamily D m hm K s (X := X)) : Prop :=
  ∀ t, QuotientFamilySame (F.val t) (G.val t)

/-- Identity whole comparisons at every stage. -/
theorem quotientFieldFlagSame_refl (F : L.quotientFieldFlagFamily D m hm K s (X := X)) : L.quotientFieldFlagSame D m hm K s F F :=
  fun t => nativeQuotientFamilySame_refl _

/-- Inverse whole comparisons at every stage. -/
theorem quotientFieldFlagSame_symm (F G : L.quotientFieldFlagFamily D m hm K s (X := X)) (h : L.quotientFieldFlagSame D m hm K s F G) : L.quotientFieldFlagSame D m hm K s G F :=
  fun t => nativeQuotientFamilySame_symm _ _ (h t)

/-- Composed whole comparisons at every stage. -/
theorem quotientFieldFlagSame_trans (F G H : L.quotientFieldFlagFamily D m hm K s (X := X))
    (h : L.quotientFieldFlagSame D m hm K s F G) (h' : L.quotientFieldFlagSame D m hm K s G H) : L.quotientFieldFlagSame D m hm K s F H :=
  fun t => nativeQuotientFamilySame_trans _ _ _ (h t) (h' t)

/-- Explicit whole-diagram setoid, with no new global instance. -/
def quotientFieldFlagSetoid : Setoid (L.quotientFieldFlagFamily D m hm K s (X := X)) where
  r := L.quotientFieldFlagSame D m hm K s
  iseqv := ⟨L.quotientFieldFlagSame_refl D m hm K s,
    fun h => L.quotientFieldFlagSame_symm D m hm K s _ _ h,
    fun h h' => L.quotientFieldFlagSame_trans D m hm K s _ _ _ h h'⟩

/-- Finite flag family classes under the explicit whole comparison relation. -/
def quotientFieldFlagClass := Quotient (L.quotientFieldFlagSetoid D m hm K s (X := X))

/-- The old flag projections jointly distinguish entire Scheme maps. -/
theorem quotientFieldFlag_hom_ext
    (v w : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) (h : ∀ t, v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t = w ≫ L.quotientFieldFiniteFlagProjection D m hm K s t) : v = w := by
  letI := L.quotientFieldFiniteFlagInclusion_mono D m hm K s
  apply (cancel_mono (L.quotientFieldFiniteFlagInclusion D m hm K s)).mp
  apply Pi.hom_ext
  intro t
  exact h t

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The classifier is derived from the incidence data, by the old finite flag criterion. -/
def quotientFieldFlagClassifier (F : L.quotientFieldFlagFamily D m hm K s (X := X)) : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  ((L.quotientFieldFiniteFamilyIncidence_components_iff D m hm K s bs F.val).mpr F.property).choose

/-- Every stage of the derived classifier is exactly the stage classifier. -/
theorem quotientFieldFlagClassifier_stage (F : L.quotientFieldFlagFamily D m hm K s (X := X)) (t : Fin s.length) :
    L.quotientFieldFlagClassifier D m hm K s bs F ≫ L.quotientFieldFiniteFlagProjection D m hm K s t = nativeQuotientFamilyClassifier (bs t) (F.val t) :=
  ((L.quotientFieldFiniteFamilyIncidence_components_iff D m hm K s bs F.val).mpr F.property).choose_spec.1 t

/-- Whole stage comparisons are equivalent to equality of the derived flag classifiers. -/
theorem quotientFieldFlagSame_iff_classifier (F G : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    L.quotientFieldFlagSame D m hm K s F G ↔ L.quotientFieldFlagClassifier D m hm K s bs F = L.quotientFieldFlagClassifier D m hm K s bs G := by
  constructor
  · intro h
    apply L.quotientFieldFlag_hom_ext D m hm K s
    intro t
    rw [L.quotientFieldFlagClassifier_stage D m hm K s bs,
      L.quotientFieldFlagClassifier_stage D m hm K s bs]
    exact nativeQuotientFamilyClassifier_same (bs t) _ _ (h t)
  · intro h t
    apply (nativeQuotientFamilySame_iff_classifier (bs t) _ _).mpr
    rw [← L.quotientFieldFlagClassifier_stage D m hm K s bs F t,
      ← L.quotientFieldFlagClassifier_stage D m hm K s bs G t,h]

/-- Every map to the L.quotientFieldFlagSame D m hm K s old flag Scheme supplies universal stage data and proved incidences. -/
def quotientFieldUniversalFlag (v : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) : L.quotientFieldFlagFamily D m hm K s (X := X) := by
  let Fs := fun t : Fin s.length => nativeUniversalQuotientFamily (v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t)
  refine ⟨Fs,?_⟩
  apply (L.quotientFieldFiniteFamilyIncidence_components_iff D m hm K s bs Fs).mp
  refine ⟨v,?_,?_⟩
  · intro t
    exact (nativeQuotientFamilyClassifier_universal (bs t) (v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t)).symm
  · intro w hw
    apply L.quotientFieldFlag_hom_ext D m hm K s
    intro t
    exact (hw t).trans (nativeQuotientFamilyClassifier_universal (bs t) (v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t))

/-- Universal data recover the map, including empty lists. -/
theorem quotientFieldFlagClassifier_universal (v : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    L.quotientFieldFlagClassifier D m hm K s bs (L.quotientFieldUniversalFlag D m hm K s bs v) = v := by
  apply L.quotientFieldFlag_hom_ext D m hm K s
  intro t
  exact (L.quotientFieldFlagClassifier_stage D m hm K s bs (L.quotientFieldUniversalFlag D m hm K s bs v) t).trans
    (nativeQuotientFamilyClassifier_universal (bs t) (v ≫ L.quotientFieldFiniteFlagProjection D m hm K s t))

/-- Both inverses of the classifying equivalence use whole stage comparisons. -/
def quotientFieldFlagClassEquiv : L.quotientFieldFlagClass D m hm K s (X := X) ≃ (X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) where
  toFun := Quotient.lift (L.quotientFieldFlagClassifier D m hm K s bs)
    (fun F G h => (L.quotientFieldFlagSame_iff_classifier D m hm K s bs F G).mp h)
  invFun := fun v => Quotient.mk _ (L.quotientFieldUniversalFlag D m hm K s bs v)
  left_inv := by
    intro q
    induction q using Quotient.ind with
    | _ F =>
      apply Quotient.sound
      exact (L.quotientFieldFlagSame_iff_classifier D m hm K s bs _ _).mpr
        (L.quotientFieldFlagClassifier_universal D m hm K s bs (L.quotientFieldFlagClassifier D m hm K s bs F))
  right_inv := L.quotientFieldFlagClassifier_universal D m hm K s bs

/-- Pullback acts on EACH stage; receiving properties and all incidences are PROVED. -/
def quotientFieldFlagPullback (f : Y ⟶ X) (F : L.quotientFieldFlagFamily D m hm K s (X := X)) : L.quotientFieldFlagFamily D m hm K s (X := Y) :=
  ⟨fun t => nativeQuotientFamilyPullback (bs t) f (F.val t),
    fun ij => nativeQuotientFamilyIncidence_pullback (bs ij.val.1) (bs ij.val.2) f _ _ (F.property ij)⟩

/-- Pullback maps both whole stage Isos and their carrier triangles. -/
theorem quotientFieldFlagPullback_same (f : Y ⟶ X) (F G : L.quotientFieldFlagFamily D m hm K s (X := X))
    (h : L.quotientFieldFlagSame D m hm K s F G) : L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagPullback D m hm K s bs f F) (L.quotientFieldFlagPullback D m hm K s bs f G) :=
  fun t => nativeQuotientFamilyPullback_same (bs t) f _ _ (h t)

/-- The classifier of the receiving data is the composite. -/
theorem quotientFieldFlagClassifier_pullback (f : Y ⟶ X) (F : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    L.quotientFieldFlagClassifier D m hm K s bs (L.quotientFieldFlagPullback D m hm K s bs f F) = f ≫ L.quotientFieldFlagClassifier D m hm K s bs F := by
  apply L.quotientFieldFlag_hom_ext D m hm K s
  intro t
  rw [L.quotientFieldFlagClassifier_stage D m hm K s bs,Category.assoc,
    L.quotientFieldFlagClassifier_stage D m hm K s bs]
  exact nativeQuotientFamilyClassifier_pullback (bs t) f (F.val t)

/-- Stage pullback descends through the explicit whole-diagram setoid. -/
def quotientFieldFlagClassPullback (f : Y ⟶ X) : L.quotientFieldFlagClass D m hm K s (X := X) → L.quotientFieldFlagClass D m hm K s (X := Y) :=
  Quotient.map (L.quotientFieldFlagPullback D m hm K s bs f) (fun {F G} h => L.quotientFieldFlagPullback_same D m hm K s bs f F G h)

/-- Classifying equivalence respects every scheme test. -/
theorem quotientFieldFlagClassEquiv_pullback (f : Y ⟶ X) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassEquiv D m hm K s bs (L.quotientFieldFlagClassPullback D m hm K s bs f q) = f ≫ L.quotientFieldFlagClassEquiv D m hm K s bs q := by
  induction q using Quotient.ind with
  | _ F => exact L.quotientFieldFlagClassifier_pullback D m hm K s bs f F

/-- Raw identity pullback retains whole source+quotient stage comparisons. -/
theorem quotientFieldFlagPullback_id (F : L.quotientFieldFlagFamily D m hm K s (X := X)) : L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagPullback D m hm K s bs (𝟙 X) F) F :=
  fun t => nativeQuotientFamilyPullback_id (bs t) (F.val t)

/-- Raw iterated/direct pullback retains whole source+quotient stage comparisons. -/
theorem quotientFieldFlagPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X) (F : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    L.quotientFieldFlagSame D m hm K s (L.quotientFieldFlagPullback D m hm K s bs g (L.quotientFieldFlagPullback D m hm K s bs f F)) (L.quotientFieldFlagPullback D m hm K s bs (g ≫ f) F) :=
  fun t => nativeQuotientFamilyPullback_comp (bs t) g f (F.val t)

/-- The family class identity law. -/
theorem quotientFieldFlagClassPullback_id (q : L.quotientFieldFlagClass D m hm K s (X := X)) : L.quotientFieldFlagClassPullback D m hm K s bs (𝟙 X) q = q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassEquiv_pullback D m hm K s bs,Category.id_comp]

/-- The family class composition law. -/
theorem quotientFieldFlagClassPullback_comp (g : Z ⟶ Y) (f : Y ⟶ X) (q : L.quotientFieldFlagClass D m hm K s (X := X)) :
    L.quotientFieldFlagClassPullback D m hm K s bs g (L.quotientFieldFlagClassPullback D m hm K s bs f q) = L.quotientFieldFlagClassPullback D m hm K s bs (g ≫ f) q := by
  apply (L.quotientFieldFlagClassEquiv D m hm K s bs).injective
  rw [L.quotientFieldFlagClassEquiv_pullback D m hm K s bs,
    L.quotientFieldFlagClassEquiv_pullback D m hm K s bs,
    L.quotientFieldFlagClassEquiv_pullback D m hm K s bs,Category.assoc]

/-- The precise finite flag family presheaf on all Scheme tests. -/
def quotientFieldFlagPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) where
  obj X := L.quotientFieldFlagClass D m hm K s (X := X.unop)
  map f := TypeCat.ofHom (L.quotientFieldFlagClassPullback D m hm K s bs f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro q
    exact L.quotientFieldFlagClassPullback_id D m hm K s bs q
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (L.quotientFieldFlagClassPullback_comp D m hm K s bs g.unop f.unop q).symm

/-- The L.quotientFieldFlagSame D m hm K s old finite flag Hom presheaf; ULift changes only the universe. -/
def quotientFieldFlagHomPresheaf : (Over (NaiveOrthogonal.Base (A := K)))ᵒᵖ ⥤ Type (u+1) where
  obj X := ULift.{u+1} (X.unop ⟶ L.quotientFieldFiniteFlagSpace D m hm K s)
  map f := TypeCat.ofHom (fun v => ⟨f.unop ≫ v.down⟩)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro v
    exact congrArg ULift.up (Category.id_comp v.down)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    exact congrArg ULift.up (Category.assoc g.unop f.unop v.down)

/-- NATURAL representation by the L.quotientFieldFlagSame D m hm K s old flag Scheme, with both component inverses. -/
def quotientFieldFlagRepresentingIso :
    L.quotientFieldFlagPresheaf D m hm K s bs ≅
      L.quotientFieldFlagHomPresheaf D m hm K s :=
  NatIso.ofComponents (fun X =>
    { hom := TypeCat.ofHom (fun q => ⟨L.quotientFieldFlagClassEquiv D m hm K s bs q⟩)
      inv := TypeCat.ofHom (fun v => (L.quotientFieldFlagClassEquiv D m hm K s bs).symm v.down)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro q
        exact (L.quotientFieldFlagClassEquiv D m hm K s bs).symm_apply_apply q
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro v
        exact congrArg ULift.up ((L.quotientFieldFlagClassEquiv D m hm K s bs).apply_symm_apply v.down) })
    (by
      intro X Y f
      apply ConcreteCategory.hom_ext
      intro q
      exact congrArg ULift.up (L.quotientFieldFlagClassEquiv_pullback D m hm K s bs f.unop q))

/-- Stage kernel exactness is derived from the stored Mono/cokernel/quotient frames. -/
def quotientFieldFlagStageKernel
    (F : L.quotientFieldFlagFamily D m hm K s (X := X)) (t : Fin s.length) :
    IsLimit (KernelFork.ofι (quotientFamilyInclusion (F.val t)) (quotientFamilyZero (F.val t))) :=
  quotientFamilyIsKernel (bs t) (F.val t)

/-- Both incidence maps of an ordered stage pair, derived from data. -/
def quotientFieldFlagMaps (F : L.quotientFieldFlagFamily D m hm K s (X := X))
    (ij : L.quotientFieldFiniteFlagPair D m hm K s) :=
  nativeQuotientFamilyIncidenceMaps (bs ij.val.2) (F.val ij.val.1) (F.val ij.val.2) (F.property ij)

/-- Both chosen stage maps have the whole carrier triangles. -/
theorem quotientFieldFlagMaps_triangles (F : L.quotientFieldFlagFamily D m hm K s (X := X))
    (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    (L.quotientFieldFlagMaps D m hm K s bs F ij).1 ≫ quotientFamilyInclusion (F.val ij.val.2) = quotientFamilyInclusion (F.val ij.val.1) ∧
      quotientFamilyProjection (F.val ij.val.1) ≫ (L.quotientFieldFlagMaps D m hm K s bs F ij).2 = quotientFamilyProjection (F.val ij.val.2) :=
  nativeQuotientFamilyIncidenceMaps_triangles (bs ij.val.2) _ _ (F.property ij)

/-- Both stage maps are identities on every diagonal. -/
theorem quotientFieldFlagMaps_id (F : L.quotientFieldFlagFamily D m hm K s (X := X)) (t : Fin s.length) :
    L.quotientFieldFlagMaps D m hm K s bs F ⟨(t,t),le_rfl⟩ = (𝟙 _,𝟙 _) :=
  L.quotientFieldFiniteFamilyIncidenceMaps_id D m hm K s bs F.val F.property t

/-- Both whole stage diagrams compose on every ordered triple, including repeated stages. -/
theorem quotientFieldFlagMaps_comp (F : L.quotientFieldFlagFamily D m hm K s (X := X))
    (i j k : Fin s.length) (hij : i ≤ j) (hjk : j ≤ k) :
    L.quotientFieldFlagMaps D m hm K s bs F ⟨(i,k),hij.trans hjk⟩ =
      ((L.quotientFieldFlagMaps D m hm K s bs F ⟨(i,j),hij⟩).1 ≫ (L.quotientFieldFlagMaps D m hm K s bs F ⟨(j,k),hjk⟩).1,
        (L.quotientFieldFlagMaps D m hm K s bs F ⟨(i,j),hij⟩).2 ≫ (L.quotientFieldFlagMaps D m hm K s bs F ⟨(j,k),hjk⟩).2) :=
  L.quotientFieldFiniteFamilyIncidenceMaps_comp D m hm K s bs F.val F.property i j k hij hjk

/-- Every Scheme test pulls both chosen stage maps literally by the functor. -/
theorem quotientFieldFlagMaps_pullback (f : Y ⟶ X) (F : L.quotientFieldFlagFamily D m hm K s (X := X))
    (ij : L.quotientFieldFiniteFlagPair D m hm K s) :
    L.quotientFieldFlagMaps D m hm K s bs (L.quotientFieldFlagPullback D m hm K s bs f F) ij =
      ((Scheme.Modules.pullback f.left).map (L.quotientFieldFlagMaps D m hm K s bs F ij).1,
        (Scheme.Modules.pullback f.left).map (L.quotientFieldFlagMaps D m hm K s bs F ij).2) :=
  nativeQuotientFamilyIncidenceMaps_pullback (bs ij.val.1) (bs ij.val.2) f _ _ (F.property ij)

/-- Every family has whole source-and-quotient comparisons with the L.quotientFieldFlagSame D m hm K s classified flag. -/
theorem quotientFieldFlag_same_universal (F : L.quotientFieldFlagFamily D m hm K s (X := X)) :
    L.quotientFieldFlagSame D m hm K s F (L.quotientFieldUniversalFlag D m hm K s bs (L.quotientFieldFlagClassifier D m hm K s bs F)) :=
  (L.quotientFieldFlagSame_iff_classifier D m hm K s bs _ _).mpr
    (L.quotientFieldFlagClassifier_universal D m hm K s bs (L.quotientFieldFlagClassifier D m hm K s bs F)).symm

/-- Whole stage comparisons automatically commute with both derived incidence maps. -/
theorem quotientFieldFlagMaps_compare (F G : L.quotientFieldFlagFamily D m hm K s (X := X))
    (ij : L.quotientFieldFiniteFlagPair D m hm K s)
    (e : quotientFamilySource (F.val ij.val.1) ≅ quotientFamilySource (G.val ij.val.1))
    (e' : quotientFamilySource (F.val ij.val.2) ≅ quotientFamilySource (G.val ij.val.2))
    (d : quotientFamilyQuotient (F.val ij.val.1) ≅ quotientFamilyQuotient (G.val ij.val.1))
    (d' : quotientFamilyQuotient (F.val ij.val.2) ≅ quotientFamilyQuotient (G.val ij.val.2))
    (he : e.hom ≫ quotientFamilyInclusion (G.val ij.val.1) = quotientFamilyInclusion (F.val ij.val.1))
    (he' : e'.hom ≫ quotientFamilyInclusion (G.val ij.val.2) = quotientFamilyInclusion (F.val ij.val.2))
    (hd : quotientFamilyProjection (F.val ij.val.1) ≫ d.hom = quotientFamilyProjection (G.val ij.val.1))
    (hd' : quotientFamilyProjection (F.val ij.val.2) ≫ d'.hom = quotientFamilyProjection (G.val ij.val.2)) :
    e.hom ≫ (L.quotientFieldFlagMaps D m hm K s bs G ij).1 = (L.quotientFieldFlagMaps D m hm K s bs F ij).1 ≫ e'.hom ∧
      d.hom ≫ (L.quotientFieldFlagMaps D m hm K s bs G ij).2 = (L.quotientFieldFlagMaps D m hm K s bs F ij).2 ≫ d'.hom := by
  have hF := L.quotientFieldFlagMaps_triangles D m hm K s bs F ij
  have hG := L.quotientFieldFlagMaps_triangles D m hm K s bs G ij
  constructor
  · letI := quotientFamilyMono (G.val ij.val.2)
    apply (cancel_mono (quotientFamilyInclusion (G.val ij.val.2))).mp
    rw [Category.assoc,hG.1,he,Category.assoc,he',hF.1]
  · apply Cofork.IsColimit.hom_ext (quotientFamilyIsCokernel (F.val ij.val.1))
    change quotientFamilyProjection (F.val ij.val.1) ≫ (d.hom ≫ (L.quotientFieldFlagMaps D m hm K s bs G ij).2) =
      quotientFamilyProjection (F.val ij.val.1) ≫ ((L.quotientFieldFlagMaps D m hm K s bs F ij).2 ≫ d'.hom)
    rw [← Category.assoc,hd,hG.2,← Category.assoc,hF.2,hd']

end LocalDensityMass.BasedLattice
