import LocalDensityMass.Foundations.FlagVarieties.GraphSheafCoefficientCoherence

/-! Coherence of the same affine tilde adjunction comparison, retaining maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass

/-- Adjoint uniqueness has this exact transpose under the adjunction. -/
theorem adjointComparison_homEquiv {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {G G' : D ⥤ C} (adj : L ⊣ G) (adj' : L' ⊣ G')
    (e : G ≅ G') (c : C) :
    adj.homEquiv _ _ (((adj.ofNatIsoRight e).leftAdjointUniq adj').hom.app c) =
      adj'.unit.app c ≫ e.inv.app (L'.obj c) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (adj.ofNatIsoRight e) adj' c
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  apply (cancel_mono (e.hom.app (L'.obj c))).mp
  rw [Category.assoc, e.inv_hom_id_app]
  exact h.trans (Category.comp_id _).symm

/-- Its whole right mate is exactly the inverse of the given right comparison. -/
theorem adjointComparison_conjugate {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {G G' : D ⥤ C} (adj : L ⊣ G) (adj' : L' ⊣ G')
    (e : G ≅ G') :
    conjugateEquiv adj' adj (((adj.ofNatIsoRight e).leftAdjointUniq adj').hom) = e.inv := by
  ext d
  simp only [conjugateEquiv_apply_app]
  rw [← Category.assoc, ← adj.homEquiv_unit, adjointComparison_homEquiv]
  rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, adj'.right_triangle_components,
    Category.id_comp]

/-- Same existing affine tilde comparison has the OLD global-section mate. -/
theorem affineTildePullbackIso_conjugate {R S : CommRingCat.{u}} (a : R ⟶ S) :
    conjugateEquiv
      ((ModuleCat.extendRestrictScalarsAdj a.hom).comp (tilde.adjunction (R := S)))
      ((tilde.adjunction (R := R)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)))
      (affineTildePullbackIso a).hom = (affinePushforwardGammaIso a).inv :=
  adjointComparison_conjugate _ _ _

/-- Same existing affine comparison is uniquely determined by that exact mate. -/
theorem affineTildePullbackIso_hom_ext {R S : CommRingCat.{u}} (a : R ⟶ S)
    (v : tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map a) ⟶
      ModuleCat.extendScalars a.hom ⋙ tilde.functor S)
    (hv : conjugateEquiv
      ((ModuleCat.extendRestrictScalarsAdj a.hom).comp (tilde.adjunction (R := S)))
      ((tilde.adjunction (R := R)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a))) v =
      (affinePushforwardGammaIso a).inv) :
    v = (affineTildePullbackIso a).hom := by
  apply (conjugateEquiv _ _).injective
  exact hv.trans (affineTildePullbackIso_conjugate a).symm

/-- Pullback congruence and pushforward congruence are mates. -/
theorem nativePullbackCongr_conjugate {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g)
      (Scheme.Modules.pullbackPushforwardAdjunction f) (Scheme.Modules.pullbackCongr h).hom =
        (Scheme.Modules.pushforwardCongr h).inv := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, conjugateEquiv_id]
  ext M U
  simp [Scheme.Modules.pushforwardCongr_inv_app_app]

/-- Scalar-extension unit has the restriction-of-scalars unit as its mate. -/
theorem nativeExtendScalarsId_conjugate (R : CommRingCat.{u}) :
    conjugateEquiv Adjunction.id (ModuleCat.extendRestrictScalarsAdj (RingHom.id R))
      (ModuleCat.extendScalarsId R).hom = (ModuleCat.restrictScalarsId R).inv := by
  change (conjugateEquiv Adjunction.id (ModuleCat.extendRestrictScalarsAdj (RingHom.id R)))
    ((conjugateEquiv Adjunction.id (ModuleCat.extendRestrictScalarsAdj (RingHom.id R))).symm
      (ModuleCat.restrictScalarsId R).inv) = _
  exact Equiv.apply_symm_apply _ _

/-- The pullback unit at Spec of the coefficient identity. -/
def affinePullbackIdIso (R : CommRingCat.{u}) :
    Scheme.Modules.pullback (Spec.map (𝟙 R)) ≅ 𝟭 (Spec R).Modules :=
  Scheme.Modules.pullbackCongr (Spec.map_id R) ≪≫ Scheme.Modules.pullbackId (Spec R)

/-- The corresponding pushforward unit, with domain. -/
def affinePushforwardIdIso (R : CommRingCat.{u}) :
    Scheme.Modules.pushforward (Spec.map (𝟙 R)) ≅ 𝟭 (Spec R).Modules :=
  Scheme.Modules.pushforwardCongr (Spec.map_id R) ≪≫ Scheme.Modules.pushforwardId (Spec R)

/-- These exact Spec-identity unit maps are mates, including the congruence. -/
theorem affinePullbackIdIso_conjugate (R : CommRingCat.{u}) :
    conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (𝟙 R)))
      (affinePullbackIdIso R).hom = (affinePushforwardIdIso R).inv := by
  change conjugateEquiv _ _ ((Scheme.Modules.pullbackCongr (Spec.map_id R)).hom ≫
    (Scheme.Modules.pullbackId (Spec R)).hom) = _
  rw [← conjugateEquiv_comp Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (Spec R))),
    Scheme.Modules.conjugateEquiv_pullbackId_hom, nativePullbackCongr_conjugate]
  rfl

/-- The same old affine tilde comparison is compatible with both units. -/
theorem affineTildePullbackIso_id (R : CommRingCat.{u}) :
    affineTildePullbackIso (𝟙 R) ≪≫
        Functor.isoWhiskerRight (ModuleCat.extendScalarsId R) (tilde.functor R) ≪≫
          Functor.leftUnitor (tilde.functor R) =
      Functor.isoWhiskerLeft (tilde.functor R) (affinePullbackIdIso R) ≪≫
        Functor.rightUnitor (tilde.functor R) := by
  let A := tilde.adjunction (R := R)
  let E := ModuleCat.extendRestrictScalarsAdj (RingHom.id R)
  let P := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (𝟙 R))
  have hE : conjugateEquiv A (E.comp A)
      (Functor.whiskerRight (ModuleCat.extendScalarsId R).hom (tilde.functor R) ≫
        (Functor.leftUnitor (tilde.functor R)).hom) =
      (Functor.rightUnitor (moduleSpecΓFunctor (R := R))).inv ≫
        Functor.whiskerLeft (moduleSpecΓFunctor (R := R)) (ModuleCat.restrictScalarsId R).inv := by
    rw [← conjugateEquiv_comp A (Adjunction.id.comp A),
      conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight, nativeExtendScalarsId_conjugate]
  have hP : conjugateEquiv A (A.comp P)
      (Functor.whiskerLeft (tilde.functor R) (affinePullbackIdIso R).hom ≫
        (Functor.rightUnitor (tilde.functor R)).hom) =
      (Functor.leftUnitor (moduleSpecΓFunctor (R := R))).inv ≫
        Functor.whiskerRight (affinePushforwardIdIso R).inv (moduleSpecΓFunctor (R := R)) := by
    rw [← conjugateEquiv_comp A (A.comp Adjunction.id),
      conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft, affinePullbackIdIso_conjugate]
  have hθ : conjugateEquiv (E.comp A) (A.comp P)
      (affineTildePullbackIso (𝟙 R)).hom = (affinePushforwardGammaIso (𝟙 R)).inv :=
    affineTildePullbackIso_conjugate (𝟙 R)
  apply Iso.ext
  apply (conjugateEquiv A (A.comp P)).injective
  change conjugateEquiv A (A.comp P)
      ((affineTildePullbackIso (𝟙 R)).hom ≫
        Functor.whiskerRight (ModuleCat.extendScalarsId R).hom (tilde.functor R) ≫
          (Functor.leftUnitor (tilde.functor R)).hom) =
      conjugateEquiv A (A.comp P)
        (Functor.whiskerLeft (tilde.functor R) (affinePullbackIdIso R).hom ≫
          (Functor.rightUnitor (tilde.functor R)).hom)
  rw [← conjugateEquiv_comp A (E.comp A), hE, hθ, hP]
  ext N x
  change x = ((affinePushforwardIdIso R).inv.app N).app ⊤ x
  simp only [affinePushforwardIdIso, Iso.trans_inv, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardId_inv_app_app,
    Scheme.Modules.pushforwardCongr_inv_app_app, ConcreteCategory.comp_apply]
  change x = N.presheaf.map (𝟙 (Opposite.op (⊤ : (Spec R).Opens))) x
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- Equality-existence retains the exact existing affine comparison. -/
theorem affineTildePullbackIsoStable_exists {R S : CommRingCat.{u}} (a : R ⟶ S) :
    ∃ e : tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map a) ≅
      ModuleCat.extendScalars a.hom ⋙ tilde.functor S, e = affineTildePullbackIso a :=
  ⟨affineTildePullbackIso a, rfl⟩

/-- Equality-selected same comparison avoids eager kernel comparisons. -/
def affineTildePullbackIsoStable {R S : CommRingCat.{u}} (a : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map a) ≅
      ModuleCat.extendScalars a.hom ⋙ tilde.functor S :=
  Classical.choose (affineTildePullbackIsoStable_exists a)

/-- The selected whole natural Iso equals the exact OLD construction, both maps included. -/
theorem affineTildePullbackIsoStable_eq {R S : CommRingCat.{u}} (a : R ⟶ S) :
    affineTildePullbackIsoStable a = affineTildePullbackIso a :=
  Classical.choose_spec (affineTildePullbackIsoStable_exists a)

/-- Each selected object comparison is EXACTLY the OLD affine object comparison. -/
theorem affineTildePullbackIsoStable_app_eq {R S : CommRingCat.{u}} (a : R ⟶ S)
    (M : ModuleCat R) : (affineTildePullbackIsoStable a).app M = affineTildePullbackObjIso a M :=
  congrArg (fun e => e.app M) (affineTildePullbackIsoStable_eq a)

/-- Equality-existence retains the exact Spec-identity pullback unit. -/
theorem affinePullbackIdIsoStable_exists (R : CommRingCat.{u}) :
    ∃ e : Scheme.Modules.pullback (Spec.map (𝟙 R)) ≅ 𝟭 (Spec R).Modules,
      e = affinePullbackIdIso R := ⟨affinePullbackIdIso R, rfl⟩

/-- Equality-selected same pullback unit prevents adjunction unfolding at objects. -/
def affinePullbackIdIsoStable (R : CommRingCat.{u}) :
    Scheme.Modules.pullback (Spec.map (𝟙 R)) ≅ 𝟭 (Spec R).Modules :=
  Classical.choose (affinePullbackIdIsoStable_exists R)

/-- This is the exact congruence followed by pullbackId, including both maps. -/
theorem affinePullbackIdIsoStable_eq (R : CommRingCat.{u}) :
    affinePullbackIdIsoStable R = affinePullbackIdIso R :=
  Classical.choose_spec (affinePullbackIdIsoStable_exists R)

/-- Same whole unit identity, in the equality-selected comparison form. -/
theorem affineTildePullbackIsoStable_id (R : CommRingCat.{u}) :
    affineTildePullbackIsoStable (𝟙 R) ≪≫
        Functor.isoWhiskerRight (ModuleCat.extendScalarsId R) (tilde.functor R) ≪≫
          Functor.leftUnitor (tilde.functor R) =
      Functor.isoWhiskerLeft (tilde.functor R) (affinePullbackIdIsoStable R) ≪≫
        Functor.rightUnitor (tilde.functor R) := by
  rw [affineTildePullbackIsoStable_eq, affinePullbackIdIsoStable_eq]
  exact affineTildePullbackIso_id R

/-- The same affine object comparison has the scalar/pullback unit triangle. -/
theorem affineTildePullbackObjIso_id (R : CommRingCat.{u}) (M : ModuleCat R) :
    (affineTildePullbackIsoStable (𝟙 R)).app M ≪≫
        (tilde.functor R).mapIso ((ModuleCat.extendScalarsId R).app M) =
      (affinePullbackIdIsoStable R).app (tilde M) := by
  exact congrArg (fun e => e.app M) (affineTildePullbackIsoStable_id R)

/-- Every Scheme pullback preserves the same whole affine unit comparison. -/
theorem affineTildePullbackObjIso_id_pullback (R : CommRingCat.{u}) (M : ModuleCat R)
    {X : Scheme.{u}} (t : X ⟶ Spec R) :
    (Scheme.Modules.pullback t).mapIso ((affineTildePullbackIsoStable (𝟙 R)).app M) ≪≫
        (Scheme.Modules.pullback t).mapIso
          ((tilde.functor R).mapIso ((ModuleCat.extendScalarsId R).app M)) =
      (Scheme.Modules.pullback t).mapIso ((affinePullbackIdIsoStable R).app (tilde M)) := by
  apply Iso.ext
  change (Scheme.Modules.pullback t).map _ ≫ (Scheme.Modules.pullback t).map _ = _
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg ((Scheme.Modules.pullback t).map)
    (congrArg (fun e => e.hom) (affineTildePullbackObjIso_id R M))

/-- Same old finite source/quotient coefficients normalize the affine unit on every Scheme. -/
theorem affineTildePullbackPi_id_pullback {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (I : Type) [Fintype I] [DecidableEq I] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback t).mapIso
        ((affineTildePullbackIsoStable (𝟙 (CommRingCat.of R))).app (ModuleCat.of R (I → R))) ≪≫
      (Scheme.Modules.pullback t).mapIso ((tilde.functor (CommRingCat.of R)).mapIso
        (SubspaceGraphChart.extendPiIso (AlgHom.id k R) I)) =
      (Scheme.Modules.pullback t).mapIso
        ((affinePullbackIdIsoStable (CommRingCat.of R)).app (SubspaceGraphChart.graphSheaf (I := I) R)) := by
  rw [SubspaceGraphChart.extendPiIso_id]
  exact affineTildePullbackObjIso_id_pullback _ _ t

/-- Same whole tensor carrier coefficient normalization retains the affine unit. -/
theorem affineTildePullbackCarrier_id_pullback {k V R : Type u} [Field k]
    [AddCommGroup V] [Module k V] [CommRing R] [Algebra k R]
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R)) :
    (Scheme.Modules.pullback t).mapIso
        ((affineTildePullbackIsoStable (𝟙 (CommRingCat.of R))).app (ModuleCat.of R (R ⊗[k] V))) ≪≫
      (Scheme.Modules.pullback t).mapIso ((tilde.functor (CommRingCat.of R)).mapIso
        (SubspaceGraphChart.extendCarrierIso (V := V) (AlgHom.id k R))) =
      (Scheme.Modules.pullback t).mapIso
        ((affinePullbackIdIsoStable (CommRingCat.of R)).app (SubspaceGraphChart.carrierSheaf (k := k) (V := V) R)) := by
  rw [SubspaceGraphChart.extendCarrierIso_id]
  exact affineTildePullbackObjIso_id_pullback _ _ t

end LocalDensityMass
