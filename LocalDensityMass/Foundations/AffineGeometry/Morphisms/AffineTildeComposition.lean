import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineTildeCoherence

/-! Composition for the same affine tilde adjunction comparison. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass

/-- Associator inverse has the inverse right associator as its mate. -/
theorem nativeAssociatorInv_conjugate
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {F : A ⥤ B} {F' : B ⥤ A} {G : B ⥤ C} {G' : C ⥤ B}
    {H : C ⥤ D} {H' : D ⥤ C} (a : F ⊣ F') (b : G ⊣ G') (c : H ⊣ H') :
    conjugateEquiv ((a.comp b).comp c) (a.comp (b.comp c))
      (Functor.associator F G H).inv = (Functor.associator H' G' F').inv := by
  have he : conjugateIsoEquiv (a.comp (b.comp c)) ((a.comp b).comp c)
      (Functor.associator F G H) = Functor.associator H' G' F' :=
    Iso.ext (conjugateEquiv_associator_hom a b c)
  exact congrArg (fun e => e.inv) he

/-- Extension-of-scalars composition inverse has the restriction composition mate. -/
theorem nativeExtendScalarsCompInv_conjugate {R S T : Type u}
    [CommRing R] [CommRing S] [CommRing T] (a : R →+* S) (b : S →+* T) :
    conjugateEquiv (ModuleCat.extendRestrictScalarsAdj (b.comp a))
      ((ModuleCat.extendRestrictScalarsAdj a).comp (ModuleCat.extendRestrictScalarsAdj b))
      (ModuleCat.extendScalarsComp a b).inv = (ModuleCat.restrictScalarsComp a b).hom := by
  change (conjugateEquiv _ _) ((conjugateEquiv _ _).symm _) = _
  exact Equiv.apply_symm_apply _ _

/-- Exact comparison from pullback of Spec of the composite to both old pullbacks. -/
def affinePullbackCompIso {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    Scheme.Modules.pullback (Spec.map (a ≫ b)) ≅
      Scheme.Modules.pullback (Spec.map a) ⋙ Scheme.Modules.pullback (Spec.map b) :=
  Scheme.Modules.pullbackCongr (Spec.map_comp a b) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map b) (Spec.map a)).symm

/-- Exact pushforward composition, including the same Spec.map_comp congruence. -/
def affinePushforwardCompIso {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    Scheme.Modules.pushforward (Spec.map b) ⋙ Scheme.Modules.pushforward (Spec.map a) ≅
      Scheme.Modules.pushforward (Spec.map (a ≫ b)) :=
  Scheme.Modules.pushforwardComp (Spec.map b) (Spec.map a) ≪≫
    (Scheme.Modules.pushforwardCongr (Spec.map_comp a b)).symm

/-- These composition maps, including congruence, are mates. -/
theorem affinePullbackCompIso_conjugate {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b)))
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (a ≫ b)))
      (affinePullbackCompIso a b).hom = (affinePushforwardCompIso a b).hom := by
  change conjugateEquiv _ _ ((Scheme.Modules.pullbackCongr (Spec.map_comp a b)).hom ≫
    (Scheme.Modules.pullbackComp (Spec.map b) (Spec.map a)).inv) = _
  rw [← conjugateEquiv_comp _
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b ≫ Spec.map a)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, nativePullbackCongr_conjugate]
  rfl

/-- The full horizontal square composite has the reverse composite of its exact mates. -/
theorem adjointSquareComposite_conjugate
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂] [Category D₀] [Category D₁] [Category D₂]
    {F₀ : C₀ ⥤ D₀} {G₀ : D₀ ⥤ C₀} {F₁ : C₁ ⥤ D₁} {G₁ : D₁ ⥤ C₁}
    {F₂ : C₂ ⥤ D₂} {G₂ : D₂ ⥤ C₂}
    {E₁ : C₀ ⥤ C₁} {R₁ : C₁ ⥤ C₀} {E₂ : C₁ ⥤ C₂} {R₂ : C₂ ⥤ C₁}
    {P₁ : D₀ ⥤ D₁} {Q₁ : D₁ ⥤ D₀} {P₂ : D₁ ⥤ D₂} {Q₂ : D₂ ⥤ D₁}
    (a₀ : F₀ ⊣ G₀) (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂)
    (e₁ : E₁ ⊣ R₁) (e₂ : E₂ ⊣ R₂) (p₁ : P₁ ⊣ Q₁) (p₂ : P₂ ⊣ Q₂)
    (θ₁ : F₀ ⋙ P₁ ⟶ E₁ ⋙ F₁) (θ₂ : F₁ ⋙ P₂ ⟶ E₂ ⋙ F₂) :
    conjugateEquiv ((e₁.comp e₂).comp a₂) (a₀.comp (p₁.comp p₂))
      ((Functor.associator F₀ P₁ P₂).inv ≫ Functor.whiskerRight θ₁ P₂ ≫
        (Functor.associator E₁ F₁ P₂).hom ≫ Functor.whiskerLeft E₁ θ₂ ≫
        (Functor.associator E₁ E₂ F₂).inv) =
      (Functor.associator G₂ R₂ R₁).inv ≫
        Functor.whiskerRight (conjugateEquiv (e₂.comp a₂) (a₁.comp p₂) θ₂) R₁ ≫
        (Functor.associator Q₂ G₁ R₁).hom ≫
        Functor.whiskerLeft Q₂ (conjugateEquiv (e₁.comp a₁) (a₀.comp p₁) θ₁) ≫
        (Functor.associator Q₂ Q₁ G₀).inv := by
  rw [← conjugateEquiv_comp _ ((a₀.comp p₁).comp p₂),
    ← conjugateEquiv_comp _ ((e₁.comp a₁).comp p₂),
    ← conjugateEquiv_comp _ (e₁.comp (a₁.comp p₂)),
    ← conjugateEquiv_comp _ (e₁.comp (e₂.comp a₂)),
    nativeAssociatorInv_conjugate, conjugateEquiv_whiskerLeft,
    conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight,
    nativeAssociatorInv_conjugate]
  simp only [Category.assoc]

/-- Scalar composition with the same categorical ring composite as domain. -/
def affineScalarCompIso {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    ModuleCat.extendScalars (a ≫ b).hom ≅
      ModuleCat.extendScalars a.hom ⋙ ModuleCat.extendScalars b.hom :=
  ModuleCat.extendScalarsComp a.hom b.hom

/-- Restriction composition with the same categorical ring composite. -/
def affineRestrictCompIso {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    ModuleCat.restrictScalars (a ≫ b).hom ≅
      ModuleCat.restrictScalars b.hom ⋙ ModuleCat.restrictScalars a.hom :=
  ModuleCat.restrictScalarsComp a.hom b.hom

/-- The same categorical-composite scalar comparison has its exact restriction mate. -/
theorem affineScalarCompIsoInv_conjugate {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    conjugateEquiv (ModuleCat.extendRestrictScalarsAdj (a ≫ b).hom)
      ((ModuleCat.extendRestrictScalarsAdj a.hom).comp (ModuleCat.extendRestrictScalarsAdj b.hom))
      (affineScalarCompIso a b).inv = (affineRestrictCompIso a b).hom :=
  nativeExtendScalarsCompInv_conjugate a.hom b.hom

/-- Exact affine comparisons, composition and all associators. -/
def affineTildePullbackCompConstruction {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map (a ≫ b)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ tilde.functor T :=
  Functor.isoWhiskerLeft (tilde.functor R) (affinePullbackCompIso a b) ≪≫
    ((Functor.associator (tilde.functor R) (Scheme.Modules.pullback (Spec.map a))
      (Scheme.Modules.pullback (Spec.map b))).symm ≪≫
    Functor.isoWhiskerRight (affineTildePullbackIso a) (Scheme.Modules.pullback (Spec.map b)) ≪≫
    Functor.associator (ModuleCat.extendScalars a.hom) (tilde.functor S)
      (Scheme.Modules.pullback (Spec.map b)) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars a.hom) (affineTildePullbackIso b) ≪≫
    (Functor.associator (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
      (tilde.functor T)).symm) ≪≫
    Functor.isoWhiskerRight (affineScalarCompIso a b).symm (tilde.functor T)



/-- Composition preserves every top-open section. -/
theorem nativePushforwardComp_hom_top {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : X.Modules) (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pushforwardComp f g).hom.app N).app ⊤ x = x := rfl

/-- Pushforward congruence for reflexive equality is the whole identity Iso. -/
theorem nativePushforwardCongr_refl {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.Modules.pushforwardCongr (show f = f from rfl) = Iso.refl _ := by
  apply Iso.ext
  ext N U x
  simp only [Scheme.Modules.pushforwardCongr_hom_app_app, eqToHom_refl,
    op_id, CategoryTheory.Functor.map_id, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]
  rfl

/-- The whole composition-congruence path preserves sections BEFORE specialization. -/
theorem nativePushforwardCompCongr_hom_top {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : k = f ≫ g)
    (N : X.Modules) (x : Γ(N, ⊤)) :
    (((Scheme.Modules.pushforwardComp f g) ≪≫
      (Scheme.Modules.pushforwardCongr h).symm).hom.app N).app ⊤ x = x := by
  subst k
  rw [nativePushforwardCongr_refl]
  exact nativePushforwardComp_hom_top f g N x

/-- Affine pushforward composition also preserves every whole global section. -/
theorem affinePushforwardCompIso_hom_top {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    (N : (Spec T).Modules) (x : Γ(N, ⊤)) :
    ((affinePushforwardCompIso a b).hom.app N).app ⊤ x = x :=
  nativePushforwardCompCongr_hom_top (Spec.map b) (Spec.map a) (Spec.map (a ≫ b))
    (Spec.map_comp a b) N x

/-- The exact right-side seven-factor composition is the direct OLD global-section map. -/
theorem affinePushforwardGammaIso_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    Functor.whiskerLeft (moduleSpecΓFunctor (R := T)) (affineRestrictCompIso a b).hom ≫
      (Functor.associator (moduleSpecΓFunctor (R := T))
        (ModuleCat.restrictScalars b.hom) (ModuleCat.restrictScalars a.hom)).inv ≫
      Functor.whiskerRight (affinePushforwardGammaIso b).inv (ModuleCat.restrictScalars a.hom) ≫
      (Functor.associator (Scheme.Modules.pushforward (Spec.map b))
        (moduleSpecΓFunctor (R := S)) (ModuleCat.restrictScalars a.hom)).hom ≫
      Functor.whiskerLeft (Scheme.Modules.pushforward (Spec.map b)) (affinePushforwardGammaIso a).inv ≫
      (Functor.associator (Scheme.Modules.pushforward (Spec.map b))
        (Scheme.Modules.pushforward (Spec.map a)) (moduleSpecΓFunctor (R := R))).inv ≫
      Functor.whiskerRight (affinePushforwardCompIso a b).hom (moduleSpecΓFunctor (R := R)) =
    (affinePushforwardGammaIso (a ≫ b)).inv := by
  apply NatTrans.ext
  funext N
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj,
    Category.id_comp, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((affinePushforwardCompIso a b).hom.app N).app ⊤ x = x
  exact affinePushforwardCompIso_hom_top a b N x

/-- The same old affine tilde comparison commutes with composition. -/
theorem affineTildePullbackIso_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T) :
    affineTildePullbackCompConstruction a b = affineTildePullbackIso (a ≫ b) := by
  let A₀ := tilde.adjunction (R := R)
  let A₁ := tilde.adjunction (R := S)
  let A₂ := tilde.adjunction (R := T)
  let E₁ := ModuleCat.extendRestrictScalarsAdj a.hom
  let E₂ := ModuleCat.extendRestrictScalarsAdj b.hom
  let E₀₂ := ModuleCat.extendRestrictScalarsAdj (a ≫ b).hom
  let P₁ := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)
  let P₂ := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map b)
  let P₀₂ := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (a ≫ b))
  apply Iso.ext
  apply affineTildePullbackIso_hom_ext
  change conjugateEquiv (E₀₂.comp A₂) (A₀.comp P₀₂)
    (Functor.whiskerLeft (tilde.functor R) (affinePullbackCompIso a b).hom ≫
      ((Functor.associator (tilde.functor R) (Scheme.Modules.pullback (Spec.map a))
        (Scheme.Modules.pullback (Spec.map b))).inv ≫
      Functor.whiskerRight (affineTildePullbackIso a).hom (Scheme.Modules.pullback (Spec.map b)) ≫
      (Functor.associator (ModuleCat.extendScalars a.hom) (tilde.functor S)
        (Scheme.Modules.pullback (Spec.map b))).hom ≫
      Functor.whiskerLeft (ModuleCat.extendScalars a.hom) (affineTildePullbackIso b).hom ≫
      (Functor.associator (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
        (tilde.functor T)).inv) ≫
      Functor.whiskerRight (affineScalarCompIso a b).inv (tilde.functor T)) = _
  rw [← conjugateEquiv_comp _ (A₀.comp (P₁.comp P₂)),
    ← conjugateEquiv_comp _ ((E₁.comp E₂).comp A₂),
    conjugateEquiv_whiskerRight, affineScalarCompIsoInv_conjugate,
    adjointSquareComposite_conjugate, conjugateEquiv_whiskerLeft,
    affinePullbackCompIso_conjugate,
    affineTildePullbackIso_conjugate, affineTildePullbackIso_conjugate]
  simpa only [Category.assoc] using affinePushforwardGammaIso_comp a b

/-- Equality-existence retains the exact seven-factor affine composite. -/
theorem affineTildePullbackCompIsoStable_exists {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    ∃ e : tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map (a ≫ b)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ tilde.functor T,
      e = affineTildePullbackCompConstruction a b :=
  ⟨affineTildePullbackCompConstruction a b, rfl⟩

/-- Equality-selected same composite prevents eager object-level adjunction unfolding. -/
def affineTildePullbackCompIsoStable {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map (a ≫ b)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ tilde.functor T :=
  Classical.choose (affineTildePullbackCompIsoStable_exists a b)

/-- The selected composite is EXACTLY the construction, including both maps. -/
theorem affineTildePullbackCompIsoStable_eq {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    affineTildePullbackCompIsoStable a b = affineTildePullbackCompConstruction a b :=
  Classical.choose_spec (affineTildePullbackCompIsoStable_exists a b)

/-- Same whole natural-Iso composition equation in the exact equality-selected forms. -/
theorem affineTildePullbackCompIsoStable_comp {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) :
    affineTildePullbackCompIsoStable a b = affineTildePullbackIsoStable (a ≫ b) := by
  rw [affineTildePullbackCompIsoStable_eq, affineTildePullbackIsoStable_eq]
  exact affineTildePullbackIso_comp a b

/-- Every coefficient module has the same full affine composition Iso, both maps included. -/
theorem affineTildePullbackObjIso_comp {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) (M : ModuleCat R) :
    (affineTildePullbackCompIsoStable a b).app M =
      (affineTildePullbackIsoStable (a ≫ b)).app M :=
  congrArg (fun e => e.app M) (affineTildePullbackCompIsoStable_comp a b)

/-- Every Scheme pullback preserves the same whole affine composition law. -/
theorem affineTildePullbackObjIso_comp_pullback {R S T : CommRingCat.{u}}
    (a : R ⟶ S) (b : S ⟶ T) (M : ModuleCat R) {X : Scheme.{u}} (t : X ⟶ Spec T) :
    (Scheme.Modules.pullback t).mapIso ((affineTildePullbackCompIsoStable a b).app M) =
      (Scheme.Modules.pullback t).mapIso ((affineTildePullbackIsoStable (a ≫ b)).app M) :=
  congrArg (fun e => (Scheme.Modules.pullback t).mapIso e) (affineTildePullbackObjIso_comp a b M)

end LocalDensityMass
