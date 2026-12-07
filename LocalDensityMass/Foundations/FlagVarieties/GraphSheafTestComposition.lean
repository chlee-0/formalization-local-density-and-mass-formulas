import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineTildeComposition

/-! Composition coherence for the same scheme test comparisons. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- The pullback associativity, with the Scheme composition transport. -/
theorem pullbackComp_associativity_iso {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    Functor.isoWhiskerLeft (Scheme.Modules.pullback h) (Scheme.Modules.pullbackComp f g) ≪≫
      Scheme.Modules.pullbackComp (f ≫ g) h =
    (Functor.associator (Scheme.Modules.pullback h) (Scheme.Modules.pullback g)
      (Scheme.Modules.pullback f)).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.pullbackComp g h) (Scheme.Modules.pullback f) ≪≫
      Scheme.Modules.pullbackComp f (g ≫ h) ≪≫
      Scheme.Modules.pullbackCongr (Category.assoc f g h).symm := by
  apply Iso.ext
  have he := Scheme.Modules.pseudofunctor_associativity f g h
  apply (cancel_epi ((Scheme.Modules.pullbackComp f (g ≫ h)).inv ≫
    Functor.whiskerRight (Scheme.Modules.pullbackComp g h).inv
      (Scheme.Modules.pullback f) ≫
    (Functor.associator (Scheme.Modules.pullback h) (Scheme.Modules.pullback g)
      (Scheme.Modules.pullback f)).hom)).mp
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, ← Functor.whiskerRight_comp_assoc, Iso.inv_hom_id, Functor.whiskerRight_id',
    Category.id_comp, Scheme.Modules.pullbackCongr,
    eqToHom_trans, eqToIso.hom] using he

/-- Pullback comparison of a whole commuting Scheme square. -/
def nativePullbackSquareIso {A B X Y : Scheme.{u}} (a : B ⟶ A) (f : Y ⟶ X)
    (t : X ⟶ A) (s : Y ⟶ B) (h : f ≫ t = s ≫ a) :
    Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback a ⋙ Scheme.Modules.pullback s :=
  Scheme.Modules.pullbackComp f t ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp s a).symm

/-- Composition respects equality in both Scheme morphisms, including whole transports. -/
theorem pullbackComp_congr_iso {X Y Z : Scheme.{u}} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') :
    Functor.isoWhiskerRight (Scheme.Modules.pullbackCongr hg) (Scheme.Modules.pullback f) ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback g') (Scheme.Modules.pullbackCongr hf) ≪≫
      Scheme.Modules.pullbackComp f' g' =
    Scheme.Modules.pullbackComp f g ≪≫
      Scheme.Modules.pullbackCongr (congrArg₂ (fun x y => x ≫ y) hf hg) := by
  subst f'; subst g'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Functor.isoWhiskerRight_refl,
    Functor.isoWhiskerLeft_refl, Iso.refl_trans, Iso.trans_refl]

/-- Pasting the two pullback-square arrows, with composition on both sides. -/
def nativePullbackSquarePaste {A B C X Y Z : Scheme.{u}}
    (a : B ⟶ A) (b : C ⟶ B) (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ A) (s : Y ⟶ B) (r : Z ⟶ C)
    (h₁ : f ≫ t = s ≫ a) (h₂ : g ≫ s = r ≫ b) :
    Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback (g ≫ f) ≅
      Scheme.Modules.pullback (b ≫ a) ⋙ Scheme.Modules.pullback r :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackComp g f).symm ≪≫
    (Functor.associator (Scheme.Modules.pullback t) (Scheme.Modules.pullback f)
      (Scheme.Modules.pullback g)).symm ≪≫
    Functor.isoWhiskerRight (nativePullbackSquareIso a f t s h₁) (Scheme.Modules.pullback g) ≪≫
    Functor.associator (Scheme.Modules.pullback a) (Scheme.Modules.pullback s)
      (Scheme.Modules.pullback g) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pullback a) (nativePullbackSquareIso b g s r h₂) ≪≫
    (Functor.associator (Scheme.Modules.pullback a) (Scheme.Modules.pullback b)
      (Scheme.Modules.pullback r)).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.pullbackComp b a) (Scheme.Modules.pullback r)

/-- Reoriented associativity retains the exact final Scheme equality transport. -/
theorem pullbackComp_associativity_tail {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (Functor.associator (Scheme.Modules.pullback h) (Scheme.Modules.pullback g)
      (Scheme.Modules.pullback f)).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.pullbackComp g h) (Scheme.Modules.pullback f) ≪≫
      Scheme.Modules.pullbackComp f (g ≫ h) =
    Functor.isoWhiskerLeft (Scheme.Modules.pullback h) (Scheme.Modules.pullbackComp f g) ≪≫
      Scheme.Modules.pullbackComp (f ≫ g) h ≪≫
      Scheme.Modules.pullbackCongr (Category.assoc f g h) := by
  have he := congrArg (fun e => e ≪≫ Scheme.Modules.pullbackCongr (Category.assoc f g h))
    (pullbackComp_associativity_iso f g h)
  simpa only [Iso.trans_assoc, Scheme.Modules.pullbackCongr, eqToIso_trans,
    eqToIso_refl, Iso.trans_refl] using he.symm

/-- Pullback composition is natural in equality of its first Scheme arrow. -/
theorem pullbackComp_congr_first {X Y Z : Scheme.{u}} {f f' : X ⟶ Y}
    (g : Y ⟶ Z) (hf : f = f') :
    Functor.isoWhiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.pullbackCongr hf) ≪≫
      Scheme.Modules.pullbackComp f' g =
    Scheme.Modules.pullbackComp f g ≪≫
      Scheme.Modules.pullbackCongr (congrArg (fun x => x ≫ g) hf) := by
  subst f'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Functor.isoWhiskerLeft_refl,
    Iso.refl_trans, Iso.trans_refl]

/-- Pullback composition is natural in equality of its second Scheme arrow. -/
theorem pullbackComp_congr_second {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    {g g' : Y ⟶ Z} (hg : g = g') :
    Functor.isoWhiskerRight (Scheme.Modules.pullbackCongr hg) (Scheme.Modules.pullback f) ≪≫
      Scheme.Modules.pullbackComp f g' =
    Scheme.Modules.pullbackComp f g ≪≫
      Scheme.Modules.pullbackCongr (congrArg (fun x => f ≫ x) hg) := by
  subst g'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Functor.isoWhiskerRight_refl,
    Iso.refl_trans, Iso.trans_refl]

/-- Whiskering a whole square, then composing, normalizes without sectionwise tests. -/
theorem nativePullbackSquare_postcompose {A B C Y Z : Scheme.{u}}
    (a : B ⟶ A) (b : C ⟶ B) (g : Z ⟶ Y) (s : Y ⟶ B) (r : Z ⟶ C)
    (h : g ≫ s = r ≫ b) (hp : g ≫ (s ≫ a) = r ≫ (b ≫ a)) :
    Functor.associator (Scheme.Modules.pullback a) (Scheme.Modules.pullback s)
      (Scheme.Modules.pullback g) ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback a) (nativePullbackSquareIso b g s r h) ≪≫
      (Functor.associator (Scheme.Modules.pullback a) (Scheme.Modules.pullback b)
        (Scheme.Modules.pullback r)).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.pullbackComp b a) (Scheme.Modules.pullback r) ≪≫
      Scheme.Modules.pullbackComp r (b ≫ a) =
    Functor.isoWhiskerRight (Scheme.Modules.pullbackComp s a) (Scheme.Modules.pullback g) ≪≫
      Scheme.Modules.pullbackComp g (s ≫ a) ≪≫ Scheme.Modules.pullbackCongr hp := by
  simp only [nativePullbackSquareIso, Functor.isoWhiskerLeft_trans, Iso.trans_assoc]
  rw [pullbackComp_associativity_tail r b a]
  simp only [← Iso.trans_assoc, ← Functor.isoWhiskerLeft_trans, Iso.symm_self_id,
    Functor.isoWhiskerLeft_refl, Iso.trans_refl, Iso.refl_trans]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
  simp only [Functor.isoWhiskerLeft_trans, Iso.trans_assoc]
  rw [← Iso.trans_assoc (Functor.isoWhiskerLeft (Scheme.Modules.pullback a)
    (Scheme.Modules.pullbackCongr h)), pullbackComp_congr_first a h]
  have he := congrArg (fun e =>
    Functor.associator (Scheme.Modules.pullback a) (Scheme.Modules.pullback s)
      (Scheme.Modules.pullback g) ≪≫ e ≪≫
      Scheme.Modules.pullbackCongr ((Category.assoc g s a).trans hp))
    (pullbackComp_associativity_iso g s a)
  simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc, Scheme.Modules.pullbackCongr,
    eqToIso_trans] using he

/-- TWO commuting Scheme squares paste to the same whole composite-square Iso. -/
theorem nativePullbackSquarePaste_eq {A B C X Y Z : Scheme.{u}}
    (a : B ⟶ A) (b : C ⟶ B) (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ A) (s : Y ⟶ B) (r : Z ⟶ C)
    (h₁ : f ≫ t = s ≫ a) (h₂ : g ≫ s = r ≫ b)
    (hc : (g ≫ f) ≫ t = r ≫ (b ≫ a)) :
    nativePullbackSquarePaste a b f g t s r h₁ h₂ =
      nativePullbackSquareIso (b ≫ a) (g ≫ f) t r hc := by
  have hp : g ≫ (s ≫ a) = r ≫ (b ≫ a) := by rw [← Category.assoc, h₂, Category.assoc]
  suffices he : nativePullbackSquarePaste a b f g t s r h₁ h₂ ≪≫
      Scheme.Modules.pullbackComp r (b ≫ a) =
      nativePullbackSquareIso (b ≫ a) (g ≫ f) t r hc ≪≫
      Scheme.Modules.pullbackComp r (b ≫ a) by
    have hh := congrArg (fun e => e ≪≫ (Scheme.Modules.pullbackComp r (b ≫ a)).symm) he
    simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using hh
  simp only [nativePullbackSquarePaste, Iso.trans_assoc]
  rw [nativePullbackSquare_postcompose a b g s r h₂ hp]
  simp only [nativePullbackSquareIso, Functor.isoWhiskerRight_trans,
    ← Functor.isoWhiskerRight_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Iso.trans_assoc (Functor.isoWhiskerRight (Scheme.Modules.pullbackCongr h₁)
    (Scheme.Modules.pullback g)), pullbackComp_congr_second g h₁]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (Functor.isoWhiskerRight (Scheme.Modules.pullbackComp f t)
    (Scheme.Modules.pullback g))]
  rw [← Iso.trans_assoc (Functor.associator (Scheme.Modules.pullback t)
    (Scheme.Modules.pullback f) (Scheme.Modules.pullback g)).symm,
    pullbackComp_associativity_tail g f t]
  simp only [← Functor.isoWhiskerLeft_symm, Iso.trans_assoc, Iso.symm_self_id_assoc,
    Scheme.Modules.pullbackCongr, eqToIso_trans, Iso.symm_self_id, Iso.trans_refl]

/-- The whole comparison associated to a functor square and affine comparison. -/
def functorSquareComparison {C₀ C₁ D₀ D₁ E₀ E₁ : Type*}
    [Category C₀] [Category C₁] [Category D₀] [Category D₁] [Category E₀] [Category E₁]
    (F₀ : C₀ ⥤ D₀) (F₁ : C₁ ⥤ D₁) (A : C₀ ⥤ C₁) (P : D₀ ⥤ D₁)
    (U₀ : D₀ ⥤ E₀) (U₁ : D₁ ⥤ E₁) (V : E₀ ⥤ E₁)
    (q : U₀ ⋙ V ≅ P ⋙ U₁) (θ : F₀ ⋙ P ≅ A ⋙ F₁) :
    F₀ ⋙ (U₀ ⋙ V) ≅ A ⋙ (F₁ ⋙ U₁) :=
  Functor.isoWhiskerLeft F₀ q ≪≫ (Functor.associator F₀ P U₁).symm ≪≫
    Functor.isoWhiskerRight θ U₁ ≪≫ Functor.associator A F₁ U₁

/-- The exact old six-factor comparison is this whole square comparison. -/
theorem tildeTestChangeIso_eq_square {R S : CommRingCat.{u}}
    (a : R ⟶ S) {X Y : Scheme.{u}} (f : Y ⟶ X) (t : X ⟶ Spec R) (s : Y ⟶ Spec S)
    (h : f ≫ t = s ≫ Spec.map a) :
    tildeTestChangeIso a f t s h =
      functorSquareComparison (tilde.functor R) (tilde.functor S)
        (ModuleCat.extendScalars a.hom) (Scheme.Modules.pullback (Spec.map a))
        (Scheme.Modules.pullback t) (Scheme.Modules.pullback s) (Scheme.Modules.pullback f)
        (nativePullbackSquareIso (Spec.map a) f t s h) (LocalDensityMass.affineTildePullbackIso a) := by
  rw [tildeTestChangeIso_eq_construction]
  simp only [tildeTestChangeConstruction, functorSquareComparison, nativePullbackSquareIso,
    Functor.isoWhiskerLeft_trans, Iso.trans_assoc]

/-- Abstract composition uses the whole square-pasting and affine-composition equalities. -/
theorem functorSquareComparison_comp
    {C₀ C₁ C₂ D₀ D₁ D₂ E₀ E₁ E₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂] [Category D₀] [Category D₁] [Category D₂]
    [Category E₀] [Category E₁] [Category E₂]
    (F₀ : C₀ ⥤ D₀) (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂)
    (A₁ : C₀ ⥤ C₁) (A₂ : C₁ ⥤ C₂) (Ac : C₀ ⥤ C₂)
    (P₁ : D₀ ⥤ D₁) (P₂ : D₁ ⥤ D₂) (Pc : D₀ ⥤ D₂)
    (U₀ : D₀ ⥤ E₀) (U₁ : D₁ ⥤ E₁) (U₂ : D₂ ⥤ E₂)
    (V₁ : E₀ ⥤ E₁) (V₂ : E₁ ⥤ E₂) (Vc : E₀ ⥤ E₂)
    (q₁ : U₀ ⋙ V₁ ≅ P₁ ⋙ U₁) (q₂ : U₁ ⋙ V₂ ≅ P₂ ⋙ U₂)
    (qc : U₀ ⋙ Vc ≅ Pc ⋙ U₂)
    (θ₁ : F₀ ⋙ P₁ ≅ A₁ ⋙ F₁) (θ₂ : F₁ ⋙ P₂ ≅ A₂ ⋙ F₂)
    (θc : F₀ ⋙ Pc ≅ Ac ⋙ F₂)
    (ee : Ac ≅ A₁ ⋙ A₂) (pp : Pc ≅ P₁ ⋙ P₂) (cc : V₁ ⋙ V₂ ≅ Vc)
    (hq : qc ≪≫ Functor.isoWhiskerRight pp U₂ =
      Functor.isoWhiskerLeft U₀ cc.symm ≪≫ (Functor.associator U₀ V₁ V₂).symm ≪≫
      Functor.isoWhiskerRight q₁ V₂ ≪≫ Functor.associator P₁ U₁ V₂ ≪≫
      Functor.isoWhiskerLeft P₁ q₂ ≪≫ (Functor.associator P₁ P₂ U₂).symm)
    (hθ : θc = Functor.isoWhiskerLeft F₀ pp ≪≫
      (Functor.associator F₀ P₁ P₂).symm ≪≫ Functor.isoWhiskerRight θ₁ P₂ ≪≫
      Functor.associator A₁ F₁ P₂ ≪≫ Functor.isoWhiskerLeft A₁ θ₂ ≪≫
      (Functor.associator A₁ A₂ F₂).symm ≪≫ Functor.isoWhiskerRight ee.symm F₂) :
    functorSquareComparison F₀ F₂ Ac Pc U₀ U₂ Vc qc θc =
      Functor.isoWhiskerLeft F₀ (Functor.isoWhiskerLeft U₀ cc.symm) ≪≫
      Functor.isoWhiskerLeft F₀ (Functor.associator U₀ V₁ V₂).symm ≪≫
      (Functor.associator F₀ (U₀ ⋙ V₁) V₂).symm ≪≫
      Functor.isoWhiskerRight (functorSquareComparison F₀ F₁ A₁ P₁ U₀ U₁ V₁ q₁ θ₁) V₂ ≪≫
      Functor.associator A₁ (F₁ ⋙ U₁) V₂ ≪≫
      Functor.isoWhiskerLeft A₁ (functorSquareComparison F₁ F₂ A₂ P₂ U₁ U₂ V₂ q₂ θ₂) ≪≫
      (Functor.associator A₁ A₂ (F₂ ⋙ U₂)).symm ≪≫
      Functor.isoWhiskerRight ee.symm (F₂ ⋙ U₂) := by
  rw [hθ]
  apply Iso.ext
  apply NatTrans.ext
  funext c
  have hqc := congrArg (fun e => e.hom.app (F₀.obj c)) hq
  simp only [functorSquareComparison, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Functor.comp_map, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.assoc] at hqc ⊢
  rw [← Category.assoc, hqc]
  simpa only [Functor.comp_map, Functor.comp_obj, Category.assoc] using
    congrArg (fun v => cc.inv.app (U₀.obj (F₀.obj c)) ≫
      V₂.map (q₁.hom.app (F₀.obj c)) ≫ v ≫
      U₂.map (θ₂.hom.app (A₁.obj c)) ≫ U₂.map (F₂.map (ee.inv.app c)))
      (q₂.hom.naturality (θ₁.hom.app c)).symm

/-- The whole square is natural in equality of its coefficient-base Scheme arrow. -/
theorem nativePullbackSquare_congr_right {A B X Y : Scheme.{u}} {a a' : B ⟶ A}
    (ha : a = a') (f : Y ⟶ X) (t : X ⟶ A) (s : Y ⟶ B)
    (h : f ≫ t = s ≫ a) (h' : f ≫ t = s ≫ a') :
    nativePullbackSquareIso a f t s h ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.pullbackCongr ha) (Scheme.Modules.pullback s) =
      nativePullbackSquareIso a' f t s h' := by
  subst a'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Functor.isoWhiskerRight_refl,
    Iso.trans_refl]

/-- The coefficient-affine square satisfies the whole composition-pasting law. -/
theorem nativePullbackSquare_affine_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b)
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (a ≫ b)) :
    nativePullbackSquareIso (Spec.map (a ≫ b)) (g ≫ f) t r hc ≪≫
      Functor.isoWhiskerRight (LocalDensityMass.affinePullbackCompIso a b)
        (Scheme.Modules.pullback r) =
    Functor.isoWhiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackComp g f).symm ≪≫
      (Functor.associator (Scheme.Modules.pullback t) (Scheme.Modules.pullback f)
        (Scheme.Modules.pullback g)).symm ≪≫
      Functor.isoWhiskerRight (nativePullbackSquareIso (Spec.map a) f t s h₁)
        (Scheme.Modules.pullback g) ≪≫
      Functor.associator (Scheme.Modules.pullback (Spec.map a)) (Scheme.Modules.pullback s)
        (Scheme.Modules.pullback g) ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback (Spec.map a))
        (nativePullbackSquareIso (Spec.map b) g s r h₂) ≪≫
      (Functor.associator (Scheme.Modules.pullback (Spec.map a))
        (Scheme.Modules.pullback (Spec.map b)) (Scheme.Modules.pullback r)).symm := by
  have hc' : (g ≫ f) ≫ t = r ≫ (Spec.map b ≫ Spec.map a) :=
    hc.trans (congrArg (fun v => r ≫ v) (Spec.map_comp a b))
  calc
    _ = (nativePullbackSquareIso (Spec.map (a ≫ b)) (g ≫ f) t r hc ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.pullbackCongr (Spec.map_comp a b))
          (Scheme.Modules.pullback r)) ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.pullbackComp (Spec.map b) (Spec.map a)).symm
          (Scheme.Modules.pullback r) := by
      simp only [LocalDensityMass.affinePullbackCompIso, Functor.isoWhiskerRight_trans, Iso.trans_assoc]
    _ = nativePullbackSquareIso (Spec.map b ≫ Spec.map a) (g ≫ f) t r hc' ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.pullbackComp (Spec.map b) (Spec.map a)).symm
          (Scheme.Modules.pullback r) := by
      rw [nativePullbackSquare_congr_right (Spec.map_comp a b) (g ≫ f) t r hc hc']
    _ = _ := by
      rw [← nativePullbackSquarePaste_eq (Spec.map a) (Spec.map b) f g t s r h₁ h₂ hc']
      simp only [nativePullbackSquarePaste, Iso.trans_assoc, ← Functor.isoWhiskerRight_trans,
        Iso.self_symm_id, Functor.isoWhiskerRight_refl, Iso.trans_refl]

/-- The iterated same old test-change maps with exact Scheme and scalar composition. -/
def tildeTestChangeCompConstruction {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b) :
    tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback (g ≫ f)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ (tilde.functor T ⋙ Scheme.Modules.pullback r) :=
  Functor.isoWhiskerLeft (tilde.functor R)
      (Functor.isoWhiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackComp g f).symm) ≪≫
    Functor.isoWhiskerLeft (tilde.functor R)
      (Functor.associator (Scheme.Modules.pullback t) (Scheme.Modules.pullback f)
        (Scheme.Modules.pullback g)).symm ≪≫
    (Functor.associator (tilde.functor R)
      (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f) (Scheme.Modules.pullback g)).symm ≪≫
    Functor.isoWhiskerRight (tildeTestChangeIso a f t s h₁) (Scheme.Modules.pullback g) ≪≫
    Functor.associator (ModuleCat.extendScalars a.hom)
      (tilde.functor S ⋙ Scheme.Modules.pullback s) (Scheme.Modules.pullback g) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars a.hom) (tildeTestChangeIso b g s r h₂) ≪≫
    (Functor.associator (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
      (tilde.functor T ⋙ Scheme.Modules.pullback r)).symm ≪≫
    Functor.isoWhiskerRight (LocalDensityMass.affineScalarCompIso a b).symm
      (tilde.functor T ⋙ Scheme.Modules.pullback r)

/-- Full Scheme-test composition for the same exact old six-factor natural comparisons. -/
theorem tildeTestChangeIso_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b)
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (a ≫ b)) :
    tildeTestChangeCompConstruction a b f g t s r h₁ h₂ =
      tildeTestChangeIso (a ≫ b) (g ≫ f) t r hc := by
  have hθ : LocalDensityMass.affineTildePullbackIso (a ≫ b) =
      Functor.isoWhiskerLeft (tilde.functor R) (LocalDensityMass.affinePullbackCompIso a b) ≪≫
      (Functor.associator (tilde.functor R) (Scheme.Modules.pullback (Spec.map a))
        (Scheme.Modules.pullback (Spec.map b))).symm ≪≫
      Functor.isoWhiskerRight (LocalDensityMass.affineTildePullbackIso a)
        (Scheme.Modules.pullback (Spec.map b)) ≪≫
      Functor.associator (ModuleCat.extendScalars a.hom) (tilde.functor S)
        (Scheme.Modules.pullback (Spec.map b)) ≪≫
      Functor.isoWhiskerLeft (ModuleCat.extendScalars a.hom) (LocalDensityMass.affineTildePullbackIso b) ≪≫
      (Functor.associator (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
        (tilde.functor T)).symm ≪≫
      Functor.isoWhiskerRight (LocalDensityMass.affineScalarCompIso a b).symm (tilde.functor T) := by
    simpa only [LocalDensityMass.affineTildePullbackCompConstruction, Iso.trans_assoc] using
      (LocalDensityMass.affineTildePullbackIso_comp a b).symm
  have he := functorSquareComparison_comp
    (tilde.functor R) (tilde.functor S) (tilde.functor T)
    (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
    (ModuleCat.extendScalars (a ≫ b).hom)
    (Scheme.Modules.pullback (Spec.map a)) (Scheme.Modules.pullback (Spec.map b))
    (Scheme.Modules.pullback (Spec.map (a ≫ b)))
    (Scheme.Modules.pullback t) (Scheme.Modules.pullback s) (Scheme.Modules.pullback r)
    (Scheme.Modules.pullback f) (Scheme.Modules.pullback g) (Scheme.Modules.pullback (g ≫ f))
    (nativePullbackSquareIso (Spec.map a) f t s h₁)
    (nativePullbackSquareIso (Spec.map b) g s r h₂)
    (nativePullbackSquareIso (Spec.map (a ≫ b)) (g ≫ f) t r hc)
    (LocalDensityMass.affineTildePullbackIso a) (LocalDensityMass.affineTildePullbackIso b)
    (LocalDensityMass.affineTildePullbackIso (a ≫ b))
    (LocalDensityMass.affineScalarCompIso a b) (LocalDensityMass.affinePullbackCompIso a b)
    (Scheme.Modules.pullbackComp g f)
    (nativePullbackSquare_affine_comp a b f g t s r h₁ h₂ hc) hθ
  rw [← tildeTestChangeIso_eq_square a f t s h₁,
    ← tildeTestChangeIso_eq_square b g s r h₂,
    ← tildeTestChangeIso_eq_square (a ≫ b) (g ≫ f) t r hc] at he
  exact he.symm

/-- Equality-existence retains the exact old-map/composition construction. -/
theorem tildeTestChangeCompIso_exists {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b) :
    ∃ e : tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback (g ≫ f)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ (tilde.functor T ⋙ Scheme.Modules.pullback r),
      e = tildeTestChangeCompConstruction a b f g t s r h₁ h₂ :=
  ⟨tildeTestChangeCompConstruction a b f g t s r h₁ h₂, rfl⟩

/-- Equality-selected exact composite avoids eager object expansion. -/
def tildeTestChangeCompIso {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b) :
    tilde.functor R ⋙ (Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback (g ≫ f)) ≅
      ModuleCat.extendScalars (a ≫ b).hom ⋙ (tilde.functor T ⋙ Scheme.Modules.pullback r) :=
  Classical.choose (tildeTestChangeCompIso_exists a b f g t s r h₁ h₂)

/-- The selected composite equals the exact construction as whole NatIso/both maps. -/
theorem tildeTestChangeCompIso_eq_construction {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b) :
    tildeTestChangeCompIso a b f g t s r h₁ h₂ =
      tildeTestChangeCompConstruction a b f g t s r h₁ h₂ :=
  Classical.choose_spec (tildeTestChangeCompIso_exists a b f g t s r h₁ h₂)

/-- Every coefficient module has the same full test-composition equation. -/
theorem tildeTestChangeObjIso_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b)
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (a ≫ b)) (M : ModuleCat R) :
    (tildeTestChangeCompIso a b f g t s r h₁ h₂).app M =
      (tildeTestChangeIso (a ≫ b) (g ≫ f) t r hc).app M := by
  have he : tildeTestChangeCompIso a b f g t s r h₁ h₂ =
      tildeTestChangeIso (a ≫ b) (g ≫ f) t r hc :=
    (tildeTestChangeCompIso_eq_construction a b f g t s r h₁ h₂).trans
      (tildeTestChangeIso_comp a b f g t s r h₁ h₂ hc)
  exact congrArg (fun e => e.app M) he

/-- Canonical affinization supplies the composite square on every pair of Scheme tests. -/
theorem canonicalTildeTestChange_comp_square {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    (g ≫ f) ≫ X.toSpecΓ = Z.toSpecΓ ≫ Spec.map (f.appTop ≫ g.appTop) := by
  rw [← Scheme.Hom.comp_appTop]
  exact Scheme.toSpecΓ_naturality (g ≫ f)

/-- Receiving coefficient frames respect whole natural-comparison composition. -/
theorem comparison_receiving_comp
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂] [Category D₀] [Category D₁] [Category D₂]
    (F₀ : C₀ ⥤ D₀) (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂)
    (A₁ : C₀ ⥤ C₁) (A₂ : C₁ ⥤ C₂) (Ac : C₀ ⥤ C₂)
    (V₁ : D₀ ⥤ D₁) (V₂ : D₁ ⥤ D₂) (Vc : D₀ ⥤ D₂)
    (θ₁ : F₀ ⋙ V₁ ≅ A₁ ⋙ F₁) (θ₂ : F₁ ⋙ V₂ ≅ A₂ ⋙ F₂)
    (θc : F₀ ⋙ Vc ≅ Ac ⋙ F₂) (ee : Ac ≅ A₁ ⋙ A₂) (cc : V₁ ⋙ V₂ ≅ Vc)
    (M : C₀) (N : C₁) (O : C₂) (e₁ : A₁.obj M ≅ N) (e₂ : A₂.obj N ≅ O)
    (he : θc.hom.app M = cc.inv.app (F₀.obj M) ≫ V₂.map (θ₁.hom.app M) ≫
      θ₂.hom.app (A₁.obj M) ≫ F₂.map (ee.inv.app M)) :
    θc.app M ≪≫ F₂.mapIso (ee.app M ≪≫ A₂.mapIso e₁ ≪≫ e₂) =
      cc.symm.app (F₀.obj M) ≪≫ V₂.mapIso (θ₁.app M ≪≫ F₁.mapIso e₁) ≪≫
        θ₂.app N ≪≫ F₂.mapIso e₂ := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Functor.comp_obj, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [he]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  rw [Iso.inv_hom_id_app_assoc]
  simp only [CategoryTheory.Functor.map_comp]
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun v => cc.inv.app (F₀.obj M) ≫ V₂.map (θ₁.hom.app M) ≫ v ≫ F₂.map e₂.hom)
      (θ₂.hom.naturality e₁.hom).symm

/-- Full composition for the same module comparisons with receiving coefficient Isos. -/
theorem tildeTestChangeModuleIso_comp {R S T : CommRingCat.{u}} (a : R ⟶ S) (b : S ⟶ T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec R) (s : Y ⟶ Spec S) (r : Z ⟶ Spec T)
    (h₁ : f ≫ t = s ≫ Spec.map a) (h₂ : g ≫ s = r ≫ Spec.map b)
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (a ≫ b))
    (M : ModuleCat R) (N : ModuleCat S) (O : ModuleCat T)
    (e₁ : (ModuleCat.extendScalars a.hom).obj M ≅ N)
    (e₂ : (ModuleCat.extendScalars b.hom).obj N ≅ O) :
    tildeTestChangeModuleIso (a ≫ b) (g ≫ f) t r hc M O
      ((LocalDensityMass.affineScalarCompIso a b).app M ≪≫
        (ModuleCat.extendScalars b.hom).mapIso e₁ ≪≫ e₂) =
      (Scheme.Modules.pullbackComp g f).symm.app
        ((Scheme.Modules.pullback t).obj (tilde M)) ≪≫
      (Scheme.Modules.pullback g).mapIso (tildeTestChangeModuleIso a f t s h₁ M N e₁) ≪≫
      tildeTestChangeModuleIso b g s r h₂ N O e₂ := by
  have he := congrArg (fun e => e.hom.app M) (tildeTestChangeIso_comp a b f g t s r h₁ h₂ hc)
  simp only [tildeTestChangeCompConstruction, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map,
    Category.comp_id, Category.id_comp, Category.assoc] at he
  have hm := comparison_receiving_comp
    (tilde.functor R ⋙ Scheme.Modules.pullback t)
    (tilde.functor S ⋙ Scheme.Modules.pullback s)
    (tilde.functor T ⋙ Scheme.Modules.pullback r)
    (ModuleCat.extendScalars a.hom) (ModuleCat.extendScalars b.hom)
    (ModuleCat.extendScalars (a ≫ b).hom)
    (Scheme.Modules.pullback f) (Scheme.Modules.pullback g) (Scheme.Modules.pullback (g ≫ f))
    (Functor.associator (tilde.functor R) (Scheme.Modules.pullback t) (Scheme.Modules.pullback f) ≪≫
      tildeTestChangeIso a f t s h₁)
    (Functor.associator (tilde.functor S) (Scheme.Modules.pullback s) (Scheme.Modules.pullback g) ≪≫
      tildeTestChangeIso b g s r h₂)
    (Functor.associator (tilde.functor R) (Scheme.Modules.pullback t)
      (Scheme.Modules.pullback (g ≫ f)) ≪≫ tildeTestChangeIso (a ≫ b) (g ≫ f) t r hc)
    (LocalDensityMass.affineScalarCompIso a b) (Scheme.Modules.pullbackComp g f)
    M N O e₁ e₂ (by
      simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.comp_map, Functor.comp_obj, Category.id_comp] using he.symm)
  let va : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback t).obj ((tilde.functor R).obj M)) ⟶
      (Scheme.Modules.pullback s).obj ((tilde.functor S).obj
        ((ModuleCat.extendScalars a.hom).obj M)) := (tildeTestChangeIso a f t s h₁).hom.app M
  apply Iso.ext
  change (tildeTestChangeIso (a ≫ b) (g ≫ f) t r hc).hom.app M ≫
      (Scheme.Modules.pullback r).map ((tilde.functor T).map
        (((LocalDensityMass.affineScalarCompIso a b).app M ≪≫
          (ModuleCat.extendScalars b.hom).mapIso e₁ ≪≫ e₂).hom)) =
    (Scheme.Modules.pullbackComp g f).inv.app ((Scheme.Modules.pullback t).obj ((tilde.functor R).obj M)) ≫
      (Scheme.Modules.pullback g).map (va ≫
        (Scheme.Modules.pullback s).map ((tilde.functor S).map e₁.hom)) ≫
      (tildeTestChangeIso b g s r h₂).hom.app N ≫
        (Scheme.Modules.pullback r).map ((tilde.functor T).map e₂.hom)
  rw [(Scheme.Modules.pullback g).map_comp]
  simpa only [va, tildeTestChangeModuleIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.mapIso_hom,
    Functor.comp_obj, Functor.comp_map, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc] using
    congrArg Iso.hom hm

open scoped TensorProduct
variable {k V R S T : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T]

/-- The same old graph Isos compose on every Scheme test. -/
theorem graphSheafTestChangeIso_comp (I : Type) [Fintype I] [DecidableEq I]
    (a : R →ₐ[k] S) (b : S →ₐ[k] T) {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
    (r : Z ⟶ Spec (CommRingCat.of T))
    (h₁ : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (h₂ : g ≫ s = r ≫ Spec.map (CommRingCat.ofHom b.toRingHom))
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (CommRingCat.ofHom (b.comp a).toRingHom)) :
    graphSheafTestChangeIso (I := I) (b.comp a) (g ≫ f) t r hc =
      (Scheme.Modules.pullbackComp g f).symm.app (pulledGraphSheaf (I := I) R t) ≪≫
      (Scheme.Modules.pullback g).mapIso (graphSheafTestChangeIso (I := I) a f t s h₁) ≪≫
      graphSheafTestChangeIso (I := I) b g s r h₂ := by
  unfold graphSheafTestChangeIso
  rw [extendPiIso_comp, coefficientCompIso_eq]
  exact tildeTestChangeModuleIso_comp (CommRingCat.ofHom a.toRingHom)
    (CommRingCat.ofHom b.toRingHom) f g t s r h₁ h₂ hc _ _ _ _ _

/-- The same whole tensor-carrier Isos compose. No basis or subspace enters this comparison. -/
theorem carrierSheafTestChangeIso_comp (a : R →ₐ[k] S) (b : S →ₐ[k] T)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
    (r : Z ⟶ Spec (CommRingCat.of T))
    (h₁ : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (h₂ : g ≫ s = r ≫ Spec.map (CommRingCat.ofHom b.toRingHom))
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (CommRingCat.ofHom (b.comp a).toRingHom)) :
    carrierSheafTestChangeIso (V := V) (b.comp a) (g ≫ f) t r hc =
      (Scheme.Modules.pullbackComp g f).symm.app (pulledCarrierSheaf (k := k) (V := V) R t) ≪≫
      (Scheme.Modules.pullback g).mapIso (carrierSheafTestChangeIso (V := V) a f t s h₁) ≪≫
      carrierSheafTestChangeIso (V := V) b g s r h₂ := by
  unfold carrierSheafTestChangeIso
  rw [extendCarrierIso_comp, coefficientCompIso_eq]
  exact tildeTestChangeModuleIso_comp (CommRingCat.ofHom a.toRingHom)
    (CommRingCat.ofHom b.toRingHom) f g t s r h₁ h₂ hc _ _ _ _ _

/-- The same old quotient Isos compose at their finite rank. -/
theorem quotientSheafTestChangeIso_comp (J : Type) [Fintype J] [DecidableEq J]
    (a : R →ₐ[k] S) (b : S →ₐ[k] T) {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
    (r : Z ⟶ Spec (CommRingCat.of T))
    (h₁ : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (h₂ : g ≫ s = r ≫ Spec.map (CommRingCat.ofHom b.toRingHom))
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (CommRingCat.ofHom (b.comp a).toRingHom)) :
    quotientSheafTestChangeIso (J := J) (b.comp a) (g ≫ f) t r hc =
      (Scheme.Modules.pullbackComp g f).symm.app (pulledQuotientSheaf (J := J) R t) ≪≫
      (Scheme.Modules.pullback g).mapIso (quotientSheafTestChangeIso (J := J) a f t s h₁) ≪≫
      quotientSheafTestChangeIso (J := J) b g s r h₂ :=
  graphSheafTestChangeIso_comp J a b f g t s r h₁ h₂ hc

/-- Equality of the coefficient composite normalizes the whole dependent square. -/
theorem graphSheafTestChangeIso_comp_of_eq (I : Type) [Fintype I] [DecidableEq I]
    (a : R →ₐ[k] S) (b : S →ₐ[k] T) (c : R →ₐ[k] T) (he : c = b.comp a) {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
    (r : Z ⟶ Spec (CommRingCat.of T))
    (h₁ : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (h₂ : g ≫ s = r ≫ Spec.map (CommRingCat.ofHom b.toRingHom))
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (CommRingCat.ofHom c.toRingHom)) :
    graphSheafTestChangeIso (I := I) c (g ≫ f) t r hc =
      (Scheme.Modules.pullbackComp g f).symm.app (pulledGraphSheaf (I := I) R t) ≪≫
      (Scheme.Modules.pullback g).mapIso (graphSheafTestChangeIso (I := I) a f t s h₁) ≪≫
      graphSheafTestChangeIso (I := I) b g s r h₂ := by
  subst c
  exact graphSheafTestChangeIso_comp I a b f g t s r h₁ h₂ hc

/-- Equality of the coefficient composite normalizes the whole dependent square. -/
theorem carrierSheafTestChangeIso_comp_of_eq (a : R →ₐ[k] S) (b : S →ₐ[k] T) (c : R →ₐ[k] T) (he : c = b.comp a)
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (t : X ⟶ Spec (CommRingCat.of R)) (s : Y ⟶ Spec (CommRingCat.of S))
    (r : Z ⟶ Spec (CommRingCat.of T))
    (h₁ : f ≫ t = s ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (h₂ : g ≫ s = r ≫ Spec.map (CommRingCat.ofHom b.toRingHom))
    (hc : (g ≫ f) ≫ t = r ≫ Spec.map (CommRingCat.ofHom c.toRingHom)) :
    carrierSheafTestChangeIso (V := V) c (g ≫ f) t r hc =
      (Scheme.Modules.pullbackComp g f).symm.app (pulledCarrierSheaf (k := k) (V := V) R t) ≪≫
      (Scheme.Modules.pullback g).mapIso (carrierSheafTestChangeIso (V := V) a f t s h₁) ≪≫
      carrierSheafTestChangeIso (V := V) b g s r h₂ := by
  subst c
  exact carrierSheafTestChangeIso_comp a b f g t s r h₁ h₂ hc

/-- GlobalPullback composition gives the same canonical graph-source coherence on every test. -/
theorem canonicalGraphSheafTestChangeIso_comp
    (X Y Z : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X) (g : Z ⟶ Y)
    (I : Type) [Fintype I] [DecidableEq I] :
    canonicalGraphSheafTestChangeIso (I := I) (g ≫ f) =
      (Scheme.Modules.pullbackComp g.left f.left).symm.app
        (pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) ≪≫
      (Scheme.Modules.pullback g.left).mapIso (canonicalGraphSheafTestChangeIso (I := I) f) ≪≫
      canonicalGraphSheafTestChangeIso (I := I) g := by
  unfold canonicalGraphSheafTestChangeIso
  exact graphSheafTestChangeIso_comp_of_eq I (NaiveOrthogonal.globalPullback f)
    (NaiveOrthogonal.globalPullback g) (NaiveOrthogonal.globalPullback (g ≫ f))
    (coefficientGlobalPullback_comp X Y Z f g) f.left g.left _ _ _ _ _ _

/-- The same canonical whole tensor-carrier coherence uses the composite globalPullback. -/
theorem canonicalCarrierSheafTestChangeIso_comp
    (X Y Z : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X) (g : Z ⟶ Y) :
    canonicalCarrierSheafTestChangeIso (V := V) (g ≫ f) =
      (Scheme.Modules.pullbackComp g.left f.left).symm.app
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) ≪≫
      (Scheme.Modules.pullback g.left).mapIso (canonicalCarrierSheafTestChangeIso (V := V) f) ≪≫
      canonicalCarrierSheafTestChangeIso (V := V) g := by
  unfold canonicalCarrierSheafTestChangeIso
  exact carrierSheafTestChangeIso_comp_of_eq (NaiveOrthogonal.globalPullback f)
    (NaiveOrthogonal.globalPullback g) (NaiveOrthogonal.globalPullback (g ≫ f))
    (coefficientGlobalPullback_comp X Y Z f g) f.left g.left _ _ _ _ _ _

/-- The canonical quotient coherence holds at every finite rank, including zero. -/
theorem canonicalQuotientSheafTestChangeIso_comp
    (X Y Z : Over (NaiveOrthogonal.Base (A := k))) (f : Y ⟶ X) (g : Z ⟶ Y)
    (J : Type) [Fintype J] [DecidableEq J] :
    canonicalQuotientSheafTestChangeIso (J := J) (g ≫ f) =
      (Scheme.Modules.pullbackComp g.left f.left).symm.app
        (pulledQuotientSheaf (J := J) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) ≪≫
      (Scheme.Modules.pullback g.left).mapIso (canonicalQuotientSheafTestChangeIso (J := J) f) ≪≫
      canonicalQuotientSheafTestChangeIso (J := J) g :=
  canonicalGraphSheafTestChangeIso_comp X Y Z f g J

end LocalDensityMass.SubspaceGraphChart
