import LocalDensityMass.Foundations.FlatDescent.OpenModuleBaseChange
import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTestComposition

/-! Coherence for the same restriction and Scheme-pullback comparisons. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Opposite
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A whole adjoint mate is determined by its exact counit equation. -/
theorem conjugate_eq_of_counit {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ d, L₂.map (β.app d) ≫ a₂.counit.app d = α.app (R₁.obj d) ≫ a₁.counit.app d) :
    conjugateEquiv a₁ a₂ α = β := by
  ext d
  apply (a₂.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    conjugateEquiv_counit]
  exact (h d).symm

/-- The existing restriction/pullback comparison has the identity right mate. -/
theorem nativeRestrictionPullback_conjugate {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.restrictAdjunction f) (Scheme.Modules.restrictFunctorIsoPullback f).hom =
      𝟙 (Scheme.Modules.pushforward f) := by
  apply conjugate_eq_of_counit
  intro M
  simpa only [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Scheme.Modules.restrictFunctorIsoPullback] using
    (Adjunction.leftAdjointUniq_hom_app_counit (Scheme.Modules.restrictAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction f) M).symm

/-- Restriction composition has EXACTLY the pushforward composition mate. -/
theorem nativeRestrictionComp_conjugate {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    conjugateEquiv ((Scheme.Modules.restrictAdjunction g).comp (Scheme.Modules.restrictAdjunction f))
      (Scheme.Modules.restrictAdjunction (f ≫ g)) (Scheme.Modules.restrictFunctorComp f g).hom =
      (Scheme.Modules.pushforwardComp f g).hom := by
  apply conjugate_eq_of_counit
  intro M
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply NatTrans.ext
  funext U
  change (((Scheme.Modules.restrictFunctor (f ≫ g)).map
      ((Scheme.Modules.pushforwardComp f g).hom.app M) ≫
      (Scheme.Modules.restrictAdjunction (f ≫ g)).counit.app M).app U.unop) =
    (((Scheme.Modules.restrictFunctorComp f g).hom.app
      ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj M) ≫
      ((Scheme.Modules.restrictAdjunction g).comp
        (Scheme.Modules.restrictAdjunction f)).counit.app M).app U.unop)
  simp only [Scheme.Modules.Hom.comp_app, nativeRestriction_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.restrictAdjunction_counit_app_app,
    Adjunction.comp_counit_app, Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.pushforward_obj_presheaf_map]
  change 𝟙 _ ≫ M.presheaf.map _ = M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _
  rw [Category.id_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1

/-- Both restriction/pullback comparisons on a composite have identity right mate. -/
theorem nativeRestrictionPullbackPair_conjugate {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      ((Scheme.Modules.restrictAdjunction g).comp (Scheme.Modules.restrictAdjunction f))
      (Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom
          (Scheme.Modules.restrictFunctor f) ≫
        Functor.whiskerLeft (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictFunctorIsoPullback f).hom) =
      𝟙 (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g) := by
  rw [← conjugateEquiv_comp _
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.restrictAdjunction f)),
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    nativeRestrictionPullback_conjugate, nativeRestrictionPullback_conjugate]
  apply NatTrans.ext
  funext M
  simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Exact restriction/pullback composition coherence as a whole natural Iso. -/
theorem nativeRestrictionPullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Scheme.Modules.restrictFunctorIsoPullback (f ≫ g) ≪≫
        (Scheme.Modules.pullbackComp f g).symm =
      Scheme.Modules.restrictFunctorComp f g ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback g)
          (Scheme.Modules.restrictFunctor f) ≪≫
        Functor.isoWhiskerLeft (Scheme.Modules.pullback g)
          (Scheme.Modules.restrictFunctorIsoPullback f) := by
  apply Iso.ext
  apply (conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.restrictAdjunction (f ≫ g))).injective
  change conjugateEquiv _ _ ((Scheme.Modules.restrictFunctorIsoPullback (f ≫ g)).hom ≫
    (Scheme.Modules.pullbackComp f g).inv) =
    conjugateEquiv _ _ ((Scheme.Modules.restrictFunctorComp f g).hom ≫
      (Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback g).hom
        (Scheme.Modules.restrictFunctor f) ≫
      Functor.whiskerLeft (Scheme.Modules.pullback g)
        (Scheme.Modules.restrictFunctorIsoPullback f).hom))
  rw [← conjugateEquiv_comp _ (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)),
    ← conjugateEquiv_comp _
      ((Scheme.Modules.restrictAdjunction g).comp (Scheme.Modules.restrictAdjunction f)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    nativeRestrictionPullback_conjugate, nativeRestrictionPullbackPair_conjugate,
    nativeRestrictionComp_conjugate]
  simp only [Category.comp_id, Category.id_comp]

/-- Reflexive restriction congruence is the whole identity Iso. -/
theorem nativeRestrictionCongr_refl {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    Scheme.Modules.restrictFunctorCongr (show f = f from rfl) = Iso.refl _ := by
  apply Iso.ext
  ext M U x
  simp only [Scheme.Modules.restrictFunctorCongr_hom_app_app, eqToHom_refl,
    op_id, CategoryTheory.Functor.map_id, Iso.refl_hom, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]
  rfl

/-- Congruence commutes with the same restriction/pullback comparisons. -/
theorem nativeRestrictionPullback_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    Scheme.Modules.restrictFunctorIsoPullback f ≪≫ Scheme.Modules.pullbackCongr h =
      Scheme.Modules.restrictFunctorCongr h ≪≫ Scheme.Modules.restrictFunctorIsoPullback g := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_refl,
    nativeRestrictionCongr_refl, Iso.refl_trans]

/-- The exact comparison for TWO consecutive open restrictions. -/
def nativeRestrictionPullbackPairIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f :=
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback g)
      (Scheme.Modules.restrictFunctor f) ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.restrictFunctorIsoPullback f)

/-- Reorient an exact whole-Iso comparison without unfolding any functors. -/
theorem wholeIsoComparison_reorient {C : Type*} [Category C] {A B A' B' : C}
    (r : A ≅ B) (p : A' ≅ B') (a : A ≅ B') (b : B ≅ A')
    (h : a ≪≫ p.symm = r ≪≫ b) : r.symm ≪≫ a = b ≪≫ p := by
  have h' := congrArg (fun e => r.symm ≪≫ e ≪≫ p) h
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl,
    ← Iso.trans_assoc r.symm r, Iso.symm_self_id, Iso.refl_trans] using h'

/-- Reoriented composition coherence with all comparison factors. -/
theorem nativeRestrictionPullback_comp_tail {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctorComp f g).symm ≪≫
        Scheme.Modules.restrictFunctorIsoPullback (f ≫ g) =
      nativeRestrictionPullbackPairIso f g ≪≫ Scheme.Modules.pullbackComp f g := by
  exact wholeIsoComparison_reorient (Scheme.Modules.restrictFunctorComp f g)
    (Scheme.Modules.pullbackComp f g) (Scheme.Modules.restrictFunctorIsoPullback (f ≫ g))
    (nativeRestrictionPullbackPairIso f g) (nativeRestrictionPullback_comp f g)

/-- Three exact whole-Iso squares compose without changing any edge. -/
theorem wholeIsoSquare_three {C : Type*} [Category C] {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : C}
    (r₁ : A₀ ≅ A₁) (r₂ : A₁ ≅ A₂) (r₃ : A₂ ≅ A₃)
    (p₁ : B₀ ≅ B₁) (p₂ : B₁ ≅ B₂) (p₃ : B₂ ≅ B₃)
    (a₀ : A₀ ≅ B₀) (a₁ : A₁ ≅ B₁) (a₂ : A₂ ≅ B₂) (a₃ : A₃ ≅ B₃)
    (h₁ : r₁ ≪≫ a₁ = a₀ ≪≫ p₁) (h₂ : r₂ ≪≫ a₂ = a₁ ≪≫ p₂)
    (h₃ : r₃ ≪≫ a₃ = a₂ ≪≫ p₃) :
    (r₁ ≪≫ r₂ ≪≫ r₃) ≪≫ a₃ = a₀ ≪≫ (p₁ ≪≫ p₂ ≪≫ p₃) := by
  simp only [Iso.trans_assoc]
  rw [h₃, ← Iso.trans_assoc r₂ a₂ p₃, h₂]
  simpa only [Iso.trans_assoc] using congrArg (fun e => e ≪≫ p₂ ≪≫ p₃) h₁

/-- The same old restriction square is the Scheme pullback square under both comparisons. -/
theorem nativeOpenSquare_restrictionPullback_coherence {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) :
    nativeOpenSquare_restrictionSquareIso p q f g h ≪≫
        nativeRestrictionPullbackPairIso q g =
      nativeRestrictionPullbackPairIso p f ≪≫ nativePullbackSquareIso g p f q h.w := by
  exact wholeIsoSquare_three
    (Scheme.Modules.restrictFunctorComp p f).symm (Scheme.Modules.restrictFunctorCongr h.w)
    (Scheme.Modules.restrictFunctorComp q g) (Scheme.Modules.pullbackComp p f)
    (Scheme.Modules.pullbackCongr h.w) (Scheme.Modules.pullbackComp q g).symm
    (nativeRestrictionPullbackPairIso p f) (Scheme.Modules.restrictFunctorIsoPullback (p ≫ f))
    (Scheme.Modules.restrictFunctorIsoPullback (q ≫ g)) (nativeRestrictionPullbackPairIso q g)
    (nativeRestrictionPullback_comp_tail p f)
    (nativeRestrictionPullback_congr h.w).symm
    (nativeRestrictionPullback_comp q g).symm

/-- Exact adjoint uniqueness transports counit evaluation of every whole arrow. -/
theorem adjointComparison_counit_map {C D : Type*} [Category C] [Category D]
    {L₀ L : C ⥤ D} {R : D ⥤ C} (a₀ : L₀ ⊣ R) (a : L ⊣ R)
    {A : C} {N : D} (β : A ⟶ R.obj N) :
    L.map β ≫ a.counit.app N =
      (a₀.leftAdjointUniq a).inv.app A ≫ L₀.map β ≫ a₀.counit.app N := by
  apply (cancel_epi ((a₀.leftAdjointUniq a).hom.app A)).mp
  rw [← (a₀.leftAdjointUniq a).hom.naturality_assoc β]
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  rw [Category.assoc, Adjunction.leftAdjointUniq_hom_app_counit]

/-- Comparison transport also retains receiving and whole maps. -/
theorem adjointComparison_counit_composite {C D : Type*} [Category C] [Category D]
    {L₀ L : C ⥤ D} {R : D ⥤ C} (a₀ : L₀ ⊣ R) (a : L ⊣ R)
    {A A' : C} {N N' : D} (i : A' ⟶ A) (β : A ⟶ R.obj N) (j : N ⟶ N') :
    L.map (i ≫ β ≫ R.map j) ≫ a.counit.app N' =
      (a₀.leftAdjointUniq a).inv.app A' ≫ L₀.map i ≫ L₀.map β ≫ a₀.counit.app N ≫ j := by
  rw [adjointComparison_counit_map a₀ a]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.comp_map, a₀.counit.naturality]
  rfl

/-- The exact existing comparison retains its counit equation at every sheaf. -/
theorem nativeRestrictionPullback_counit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : X.Modules) :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
        ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M =
      (Scheme.Modules.restrictAdjunction f).counit.app M :=
  Adjunction.leftAdjointUniq_hom_app_counit (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M

/-- The exact paired forward comparison retains both factors. -/
theorem nativeRestrictionPullbackPairIso_hom_app {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] (M : Z.Modules) :
    (nativeRestrictionPullbackPairIso f g).hom.app M =
      (Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) ≫
        (Scheme.Modules.restrictFunctorIsoPullback f).hom.app ((Scheme.Modules.pullback g).obj M) := rfl

/-- The exact paired inverse retains both inverse factors. -/
theorem nativeRestrictionPullbackPairIso_inv_app {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] (M : Z.Modules) :
    (nativeRestrictionPullbackPairIso f g).inv.app M =
      (Scheme.Modules.restrictFunctorIsoPullback f).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.restrictFunctor f).map ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app M) := rfl

/-- The constructed same base-change Iso satisfies the Scheme-adjunction counit. -/
theorem nativeOpenSquare_pullbackPushforwardIso_counit {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (Scheme.Modules.pullback p).map
        ((nativeOpenSquare_pullbackPushforwardIso p q f g h).hom.app M) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app
        ((Scheme.Modules.pullback q).obj M) =
    (nativePullbackSquareIso g p f q h.w).hom.app ((Scheme.Modules.pushforward g).obj M) ≫
      (Scheme.Modules.pullback q).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app M) := by
  rw [nativeOpenSquare_pullbackPushforwardIso_hom]
  rw [adjointComparison_counit_composite (Scheme.Modules.restrictAdjunction p)
    (Scheme.Modules.pullbackPushforwardAdjunction p)]
  change (Scheme.Modules.restrictFunctorIsoPullback p).inv.app _ ≫
    (Scheme.Modules.restrictFunctor p).map
      ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app _) ≫
    (Scheme.Modules.restrictFunctor p).map
      ((nativeOpenSquare_restrictPushforwardIso p q f g h).hom.app M) ≫
    (Scheme.Modules.restrictAdjunction p).counit.app _ ≫
      (Scheme.Modules.restrictFunctorIsoPullback q).hom.app M = _
  rw [reassoc_of% (nativeOpenSquare_restrictPushforwardIso_counit p q f g h M)]
  rw [← nativeRestrictionPullback_counit g M]
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    (Scheme.Modules.restrictFunctorIsoPullback q).hom.naturality]
  have hc := congrArg (fun e => e.hom.app ((Scheme.Modules.pushforward g).obj M))
    (nativeOpenSquare_restrictionPullback_coherence p q f g h)
  have he : (nativeRestrictionPullbackPairIso p f).inv.app ((Scheme.Modules.pushforward g).obj M) ≫
      (nativeOpenSquare_restrictionSquareIso p q f g h).hom.app ((Scheme.Modules.pushforward g).obj M) ≫
      (nativeRestrictionPullbackPairIso q g).hom.app ((Scheme.Modules.pushforward g).obj M) =
      (nativePullbackSquareIso g p f q h.w).hom.app ((Scheme.Modules.pushforward g).obj M) := by
    apply (cancel_epi ((nativeRestrictionPullbackPairIso p f).hom.app
      ((Scheme.Modules.pushforward g).obj M))).mp
    simpa only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc] using hc
  simpa only [nativeRestrictionPullbackPairIso_inv_app, nativeRestrictionPullbackPairIso_hom_app,
    Category.assoc] using congrArg (fun a => a ≫ (Scheme.Modules.pullback q).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app M)) he

/-- Same Scheme comparison is the Scheme-adjoint hom-set transpose. -/
theorem nativeOpenSquare_pullbackPushforwardIso_mate {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
      ((nativePullbackSquareIso g p f q h.w).hom.app ((Scheme.Modules.pushforward g).obj M) ≫
        (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app M)) =
      (nativeOpenSquare_pullbackPushforwardIso p q f g h).hom.app M := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact (nativeOpenSquare_pullbackPushforwardIso_counit p q f g h M).symm

/-- A base-change counit equation transposes every whole test, retaining its input arrow. -/
theorem wholeBaseChange_test_mate
    {C A B D : Type*} [Category C] [Category A] [Category B] [Category D]
    {F : C ⥤ A} {H : B ⥤ D} {Lg : C ⥤ B} {Rg : B ⥤ C}
    {Lp : A ⥤ D} {Rp : D ⥤ A} (ag : Lg ⊣ Rg) (ap : Lp ⊣ Rp)
    (σ : F ⋙ Lp ⟶ Lg ⋙ H) (β : Rg ⋙ F ⟶ H ⋙ Rp)
    (hb : ∀ M, Lp.map (β.app M) ≫ ap.counit.app (H.obj M) =
      σ.app (Rg.obj M) ≫ H.map (ag.counit.app M))
    {E : C} {Q : B} {S : A} (t : Lg.obj E ⟶ Q) (s : S ⟶ F.obj E) :
    ap.homEquiv _ _ (Lp.map s ≫ σ.app E ≫ H.map t) =
      s ≫ F.map (ag.homEquiv _ _ t) ≫ β.app Q := by
  apply (ap.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hb Q, ← CategoryTheory.Functor.comp_map,
    σ.naturality_assoc]
  rw [CategoryTheory.Functor.comp_map, ← H.map_comp]
  change Lp.map s ≫ σ.app E ≫ H.map t =
    Lp.map s ≫ σ.app E ≫ H.map ((ag.homEquiv E Q).symm (ag.homEquiv E Q t))
  rw [Equiv.symm_apply_apply]

/-- Adjoint transposition detects zero on whole arrows in additive categories. -/
theorem wholeAdjoint_transpose_zero_iff {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {F : C ⥤ D} {G : D ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (adj : F ⊣ G) {A : C} {B : D} (t : F.obj A ⟶ B) :
    adj.homEquiv _ _ t = 0 ↔ t = 0 := by
  simpa only [Category.id_comp, CategoryTheory.Functor.map_id] using
    wholeAdjoint_zero_iff adj t (𝟙 A)

/-- Every mixed test vanishes iff its exact whole overlap transpose vanishes. -/
theorem nativeOpenSquare_test_zero_iff {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) {E : Z.Modules} {Q : Y.Modules} {S : X.Modules}
    (t : (Scheme.Modules.pullback g).obj E ⟶ Q)
    (s : S ⟶ (Scheme.Modules.pullback f).obj E) :
    s ≫ (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ t) = 0 ↔
      (Scheme.Modules.pullback p).map s ≫
        (nativePullbackSquareIso g p f q h.w).hom.app E ≫
        (Scheme.Modules.pullback q).map t = 0 := by
  let e := nativeOpenSquare_pullbackPushforwardIso p q f g h
  have hm := wholeBaseChange_test_mate
    (Scheme.Modules.pullbackPushforwardAdjunction g) (Scheme.Modules.pullbackPushforwardAdjunction p)
    (nativePullbackSquareIso g p f q h.w).hom e.hom
    (nativeOpenSquare_pullbackPushforwardIso_counit p q f g h) t s
  rw [← wholeAdjoint_transpose_zero_iff (Scheme.Modules.pullbackPushforwardAdjunction p), hm]
  constructor
  · intro hz
    rw [← Category.assoc, hz, zero_comp]
  · intro hz
    apply (cancel_mono (e.hom.app Q)).mp
    simpa only [zero_comp, Category.assoc] using hz

/-- An equality-selected square exists with EXACTLY the old construction. -/
theorem nativePullbackSquareIsoStable_exists {A B X Y : Scheme.{u}}
    (a : B ⟶ A) (f : Y ⟶ X) (t : X ⟶ A) (s : Y ⟶ B) (h : f ≫ t = s ≫ a) :
    ∃ e : Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback a ⋙ Scheme.Modules.pullback s,
      e = nativePullbackSquareIso a f t s h := ⟨nativePullbackSquareIso a f t s h, rfl⟩

/-- Equality-selected same square avoids unfolding adjunctions at whole modules. -/
def nativePullbackSquareIsoStable {A B X Y : Scheme.{u}}
    (a : B ⟶ A) (f : Y ⟶ X) (t : X ⟶ A) (s : Y ⟶ B) (h : f ≫ t = s ≫ a) :
    Scheme.Modules.pullback t ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback a ⋙ Scheme.Modules.pullback s :=
  Classical.choose (nativePullbackSquareIsoStable_exists a f t s h)

/-- Whole equality to exact construction, retaining both maps. -/
theorem pullbackSquareIsoStable_eq {A B X Y : Scheme.{u}}
    (a : B ⟶ A) (f : Y ⟶ X) (t : X ⟶ A) (s : Y ⟶ B) (h : f ≫ t = s ≫ a) :
    nativePullbackSquareIsoStable a f t s h = nativePullbackSquareIso a f t s h :=
  Classical.choose_spec (nativePullbackSquareIsoStable_exists a f t s h)

/-- The same whole mixed-test criterion in its PROVED exact comparison form. -/
theorem nativeOpenSquare_test_zero_iff_stable {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) {E : Z.Modules} {Q : Y.Modules} {S : X.Modules}
    (t : (Scheme.Modules.pullback g).obj E ⟶ Q)
    (s : S ⟶ (Scheme.Modules.pullback f).obj E) :
    s ≫ (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ t) = 0 ↔
      (Scheme.Modules.pullback p).map s ≫
        (nativePullbackSquareIsoStable g p f q h.w).hom.app E ≫
        (Scheme.Modules.pullback q).map t = 0 := by
  rw [pullbackSquareIsoStable_eq]
  exact nativeOpenSquare_test_zero_iff p q f g h t s

/-- Equality-selected base change exists with exact old construction. -/
theorem nativeOpenSquare_pullbackPushforwardIsoStable_exists {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q] (h : IsPullback p q f g) :
    ∃ e : Scheme.Modules.pushforward g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback q ⋙ Scheme.Modules.pushforward p,
      e = nativeOpenSquare_pullbackPushforwardIso p q f g h :=
  ⟨nativeOpenSquare_pullbackPushforwardIso p q f g h, rfl⟩

/-- Same base change in an exact equality-selected form for consumers. -/
def nativeOpenSquare_pullbackPushforwardIsoStable {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q] (h : IsPullback p q f g) :
    Scheme.Modules.pushforward g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback q ⋙ Scheme.Modules.pushforward p :=
  Classical.choose (nativeOpenSquare_pullbackPushforwardIsoStable_exists p q f g h)

/-- Both maps are PROVED equal to the exact existing base-change construction. -/
theorem openSquare_pullbackPushforwardIsoStable_eq {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion q] (h : IsPullback p q f g) :
    nativeOpenSquare_pullbackPushforwardIsoStable p q f g h =
      nativeOpenSquare_pullbackPushforwardIso p q f g h :=
  Classical.choose_spec (nativeOpenSquare_pullbackPushforwardIsoStable_exists p q f g h)

/-- The same exact Scheme mate, with both equality-selected comparisons authenticated. -/
theorem nativeOpenSquare_pullbackPushforwardIsoStable_mate {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] [IsOpenImmersion f] [IsOpenImmersion g]
    (h : IsPullback p q f g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
      ((nativePullbackSquareIsoStable g p f q h.w).hom.app ((Scheme.Modules.pushforward g).obj M) ≫
        (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app M)) =
      (nativeOpenSquare_pullbackPushforwardIsoStable p q f g h).hom.app M := by
  rw [pullbackSquareIsoStable_eq, openSquare_pullbackPushforwardIsoStable_eq]
  exact nativeOpenSquare_pullbackPushforwardIso_mate p q f g h M

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The exact whole-overlap transpose of the same old mixed chart test. -/
def atlasMixedTestOverlapArrow (b c : Basis (I ⊕ J) k V) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).obj
        (chartGraphSheaf (k := k) (I := I) (J := J)) ⟶
      (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).obj
        (chartQuotientSheaf (k := k) (I := I) (J := J)) :=
  (Scheme.Modules.pullback (overlapInclusion (basisMatrix b c)).left).map
      (atlasChartGraphIntoPulledCarrier b) ≫
    (nativePullbackSquareIsoStable (basisGluedChart c) (overlapInclusion (basisMatrix b c)).left
      (basisGluedChart b) (overlapSender (basisMatrix b c)).left
      (atlasOverlapSquare b c).w).hom.app (atlasCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≫
    (Scheme.Modules.pullback (overlapSender (basisMatrix b c)).left).map
      ((atlasCarrierChartIso c).hom ≫ chartGraphSheafProjection c)

/-- Same mixed test zero IFF its exact whole overlap transpose is zero. -/
theorem atlasMixedTest_zero_iff (b c : Basis (I ⊕ J) k V) :
    atlasChartGraphIntoPulledCarrier b ≫
        (Scheme.Modules.pullback (basisGluedChart b)).map (atlasChartTest c) = 0 ↔
      atlasMixedTestOverlapArrow b c = 0 := by
  letI := basisGluedChart_open b
  letI := basisGluedChart_open c
  letI := overlapInclusion_open (basisMatrix b c)
  letI := basisOverlapSender_open b c
  exact nativeOpenSquare_test_zero_iff_stable
    (overlapInclusion (basisMatrix b c)).left (overlapSender (basisMatrix b c)).left
    (basisGluedChart b) (basisGluedChart c) (atlasOverlapSquare b c)
    ((atlasCarrierChartIso c).hom ≫ chartGraphSheafProjection c)
    (atlasChartGraphIntoPulledCarrier b)

end LocalDensityMass.SubspaceGraphChart
