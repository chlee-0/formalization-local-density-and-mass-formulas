import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineTildeCoherence

/-! Identity coherence for the same scheme test graph sheaf maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Both pullback unit laws, including an equal-identity receiving arrow. -/
theorem pullback_identity_square {X S : Scheme.{u}} (t : X ⟶ S) (v : S ⟶ S)
    (hv : v = 𝟙 S) (h : (𝟙 X) ≫ t = t ≫ v) :
    (Scheme.Modules.pullbackComp (𝟙 X) t).hom ≫
      (Scheme.Modules.pullbackCongr h).hom ≫
      (Scheme.Modules.pullbackComp t v).inv ≫
      Functor.whiskerRight
        ((Scheme.Modules.pullbackCongr hv ≪≫ Scheme.Modules.pullbackId S).hom)
          (Scheme.Modules.pullback t) ≫
      (Functor.leftUnitor (Scheme.Modules.pullback t)).hom =
    Functor.whiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackId X).hom ≫
      (Functor.rightUnitor (Scheme.Modules.pullback t)).hom := by
  subst v
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_trans]
  apply (cancel_epi (Scheme.Modules.pullbackComp (𝟙 X) t).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  rw [Scheme.Modules.pseudofunctor_left_unitality,
    Scheme.Modules.pseudofunctor_right_unitality]
  change eqToHom (congrArg (fun z : X ⟶ S => Scheme.Modules.pullback z) h) ≫
    eqToHom (by simp only [Category.comp_id]) = eqToHom (by simp only [Category.id_comp])
  rw [eqToHom_trans]

/-- Functor square normalization uses only the affine unit equation. -/
theorem functor_square_unit {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (P : D ⥤ D) (U : D ⥤ E) (V : E ⥤ E) (A : C ⥤ C)
    (W : D ⥤ E) (g : U ⋙ V ≅ W) (q : W ≅ P ⋙ U)
    (θ : F ⋙ P ≅ A ⋙ F) (ε : A ≅ 𝟭 C) (p : P ≅ 𝟭 D)
    (hθ : θ ≪≫ Functor.isoWhiskerRight ε F ≪≫ Functor.leftUnitor F =
      Functor.isoWhiskerLeft F p ≪≫ Functor.rightUnitor F) :
    Functor.isoWhiskerLeft F g ≪≫ Functor.isoWhiskerLeft F q ≪≫
      (Functor.associator F P U).symm ≪≫ Functor.isoWhiskerRight θ U ≪≫
      Functor.associator A F U ≪≫ Functor.isoWhiskerRight ε (F ⋙ U) ≪≫
      Functor.leftUnitor (F ⋙ U) =
    Functor.isoWhiskerLeft F (g ≪≫ q ≪≫ Functor.isoWhiskerRight p U ≪≫ Functor.leftUnitor U) := by
  apply Iso.ext
  ext c
  have hc := congrArg (fun e => e.hom.app c) hθ
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, Functor.comp_map,
    Functor.comp_obj, Functor.id_obj,
    Category.comp_id, Category.id_comp] at hc ⊢
  have hc' : θ.hom.app c ≫ F.map (ε.hom.app c) = p.hom.app (F.obj c) := by
    simpa only [Category.comp_id] using hc
  have hm := congrArg (fun v => U.map v) hc'
  rw [U.map_comp] at hm
  simpa only [Category.assoc, Category.comp_id] using
    congrArg (fun v => g.hom.app (F.obj c) ≫ q.hom.app (F.obj c) ≫ v) hm


/-- The six-factor construction, with its exact association, normalizes abstractly. -/
theorem functor_square_unit_explicit {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (P : D ⥤ D) (U : D ⥤ E) (V : E ⥤ E) (A : C ⥤ C)
    (W W' : D ⥤ E) (g₁ : U ⋙ V ≅ W) (g₂ : W ≅ W') (q : W' ≅ P ⋙ U)
    (θ : F ⋙ P ≅ A ⋙ F) (ε : A ≅ 𝟭 C) (p : P ≅ 𝟭 D)
    (hθ : θ ≪≫ Functor.isoWhiskerRight ε F ≪≫ Functor.leftUnitor F =
      Functor.isoWhiskerLeft F p ≪≫ Functor.rightUnitor F)
    (r : U ⋙ V ≅ U)
    (hr : (g₁ ≪≫ g₂) ≪≫ q ≪≫ Functor.isoWhiskerRight p U ≪≫ Functor.leftUnitor U = r) :
    (Functor.isoWhiskerLeft F g₁ ≪≫ Functor.isoWhiskerLeft F g₂ ≪≫
      Functor.isoWhiskerLeft F q ≪≫ (Functor.associator F P U).symm ≪≫
      Functor.isoWhiskerRight θ U ≪≫ Functor.associator A F U) ≪≫
      Functor.isoWhiskerRight ε (F ⋙ U) ≪≫ Functor.leftUnitor (F ⋙ U) =
    Functor.isoWhiskerLeft F r := by
  have he := functor_square_unit F P U V A W' (g₁ ≪≫ g₂) q θ ε p hθ
  rw [hr] at he
  simpa only [Functor.isoWhiskerLeft_trans, Iso.trans_assoc] using he

/-- The same full test-change comparison at the identity, as a whole natural Iso. -/
theorem tildeTestChangeIso_id (R : CommRingCat.{u}) {X : Scheme.{u}}
    (t : X ⟶ Spec R) (h : (𝟙 X) ≫ t = t ≫ Spec.map (𝟙 R)) :
    tildeTestChangeIso (𝟙 R) (𝟙 X) t t h ≪≫
      Functor.isoWhiskerRight (ModuleCat.extendScalarsId R)
        (tilde.functor R ⋙ Scheme.Modules.pullback t) ≪≫
      Functor.leftUnitor (tilde.functor R ⋙ Scheme.Modules.pullback t) =
    Functor.isoWhiskerLeft (tilde.functor R)
      (Functor.isoWhiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackId X) ≪≫
        Functor.rightUnitor (Scheme.Modules.pullback t)) := by
  have hp : (Scheme.Modules.pullbackComp (𝟙 X) t ≪≫ Scheme.Modules.pullbackCongr h) ≪≫
      (Scheme.Modules.pullbackComp t (Spec.map (𝟙 R))).symm ≪≫
      Functor.isoWhiskerRight (LocalDensityMass.affinePullbackIdIso R) (Scheme.Modules.pullback t) ≪≫
      Functor.leftUnitor (Scheme.Modules.pullback t) =
      Functor.isoWhiskerLeft (Scheme.Modules.pullback t) (Scheme.Modules.pullbackId X) ≪≫
        Functor.rightUnitor (Scheme.Modules.pullback t) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, LocalDensityMass.affinePullbackIdIso, Category.assoc] using
      pullback_identity_square t (Spec.map (𝟙 R)) (Spec.map_id R) h
  calc
    _ = tildeTestChangeConstruction (𝟙 R) (𝟙 X) t t h ≪≫
        Functor.isoWhiskerRight (ModuleCat.extendScalarsId R)
          (tilde.functor R ⋙ Scheme.Modules.pullback t) ≪≫
        Functor.leftUnitor (tilde.functor R ⋙ Scheme.Modules.pullback t) :=
      congrArg (fun e => e ≪≫ Functor.isoWhiskerRight (ModuleCat.extendScalarsId R)
        (tilde.functor R ⋙ Scheme.Modules.pullback t) ≪≫
        Functor.leftUnitor (tilde.functor R ⋙ Scheme.Modules.pullback t))
        (tildeTestChangeIso_eq_construction (𝟙 R) (𝟙 X) t t h)
    _ = _ := functor_square_unit_explicit (tilde.functor R)
      (Scheme.Modules.pullback (Spec.map (𝟙 R))) (Scheme.Modules.pullback t)
      (Scheme.Modules.pullback (𝟙 X)) (ModuleCat.extendScalars (𝟙 R : R ⟶ R).hom)
      (Scheme.Modules.pullback ((𝟙 X) ≫ t)) (Scheme.Modules.pullback (t ≫ Spec.map (𝟙 R)))
      (Scheme.Modules.pullbackComp (𝟙 X) t) (Scheme.Modules.pullbackCongr h)
      (Scheme.Modules.pullbackComp t (Spec.map (𝟙 R))).symm
      (LocalDensityMass.affineTildePullbackIso (𝟙 R)) (ModuleCat.extendScalarsId R)
      (LocalDensityMass.affinePullbackIdIso R) (LocalDensityMass.affineTildePullbackIso_id R) _ hp

/-- Equality-existence retains the exact arbitrary-Scheme pullback unit. -/
theorem testPullbackIdIso_exists (X : Scheme.{u}) :
    ∃ e : Scheme.Modules.pullback (𝟙 X) ≅ 𝟭 X.Modules,
      e = Scheme.Modules.pullbackId X := ⟨Scheme.Modules.pullbackId X, rfl⟩

/-- Equality-selected same unit avoids eager adjunction unfolding at objects. -/
def testPullbackIdIso (X : Scheme.{u}) : Scheme.Modules.pullback (𝟙 X) ≅ 𝟭 X.Modules :=
  Classical.choose (testPullbackIdIso_exists X)

/-- The selected unit equals the exact pullbackId, including both maps. -/
theorem testPullbackIdIso_eq (X : Scheme.{u}) :
    testPullbackIdIso X = Scheme.Modules.pullbackId X :=
  Classical.choose_spec (testPullbackIdIso_exists X)

/-- Same full test-change at coefficient and Scheme identity is the unit. -/
theorem tildeTestChangeModuleIso_id (R : CommRingCat.{u}) {X : Scheme.{u}}
    (t : X ⟶ Spec R) (h : (𝟙 X) ≫ t = t ≫ Spec.map (𝟙 R)) (M : ModuleCat R) :
    tildeTestChangeModuleIso (𝟙 R) (𝟙 X) t t h M M ((ModuleCat.extendScalarsId R).app M) =
      (testPullbackIdIso X).app ((Scheme.Modules.pullback t).obj (tilde M)) := by
  have he := tildeTestChangeIso_id R t h
  rw [← testPullbackIdIso_eq X] at he
  exact congrArg (fun e => e.app M) he

variable {k V R : Type u} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [Algebra k R]

/-- The OLD finite comparison at identity equals the same whole sheaf unit. -/
theorem graphSheafTestChangeIso_id (I : Type) [Fintype I] [DecidableEq I]
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R))
    (h : (𝟙 X) ≫ t = t ≫ Spec.map (𝟙 (CommRingCat.of R))) :
    graphSheafTestChangeIso (I := I) (AlgHom.id k R) (𝟙 X) t t h =
      (testPullbackIdIso X).app (pulledGraphSheaf (I := I) R t) := by
  unfold graphSheafTestChangeIso
  rw [extendPiIso_id]
  exact tildeTestChangeModuleIso_id (CommRingCat.of R) t h _

/-- The OLD whole tensor-carrier comparison at identity equals the same sheaf unit. -/
theorem carrierSheafTestChangeIso_id {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R))
    (h : (𝟙 X) ≫ t = t ≫ Spec.map (𝟙 (CommRingCat.of R))) :
    carrierSheafTestChangeIso (V := V) (AlgHom.id k R) (𝟙 X) t t h =
      (testPullbackIdIso X).app (pulledCarrierSheaf (k := k) (V := V) R t) := by
  unfold carrierSheafTestChangeIso
  rw [extendCarrierIso_id]
  exact tildeTestChangeModuleIso_id (CommRingCat.of R) t h _

/-- The OLD quotient comparison at its rank equals the same whole sheaf unit. -/
theorem quotientSheafTestChangeIso_id (J : Type) [Fintype J] [DecidableEq J]
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R))
    (h : (𝟙 X) ≫ t = t ≫ Spec.map (𝟙 (CommRingCat.of R))) :
    quotientSheafTestChangeIso (J := J) (AlgHom.id k R) (𝟙 X) t t h =
      (testPullbackIdIso X).app (pulledQuotientSheaf (J := J) R t) := by
  exact graphSheafTestChangeIso_id (k := k) J t h

/-- Equality of the coefficient hom with identity normalizes all dependent square proofs. -/
theorem graphSheafTestChangeIso_id_of_eq (I : Type) [Fintype I] [DecidableEq I]
    (a : R →ₐ[k] R) (ha : a = AlgHom.id k R) {X : Scheme.{u}}
    (t : X ⟶ Spec (CommRingCat.of R))
    (h : (𝟙 X) ≫ t = t ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) :
    graphSheafTestChangeIso (I := I) a (𝟙 X) t t h =
      (testPullbackIdIso X).app (pulledGraphSheaf (I := I) R t) := by
  subst a
  exact graphSheafTestChangeIso_id I t h

/-- Same identity normalization for the whole-carrier hom and dependent square. -/
theorem carrierSheafTestChangeIso_id_of_eq (a : R →ₐ[k] R) (ha : a = AlgHom.id k R)
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of R))
    (h : (𝟙 X) ≫ t = t ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) :
    carrierSheafTestChangeIso (V := V) a (𝟙 X) t t h =
      (testPullbackIdIso X).app (pulledCarrierSheaf (k := k) (V := V) R t) := by
  subst a
  exact carrierSheafTestChangeIso_id t h

/-- GlobalPullback at the identity gives the OLD canonical source unit on every X. -/
theorem canonicalGraphSheafTestChangeIso_id
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (I : Type) [Fintype I] [DecidableEq I] :
    canonicalGraphSheafTestChangeIso (I := I) (𝟙 X) =
      (testPullbackIdIso X.left).app
        (pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) := by
  unfold canonicalGraphSheafTestChangeIso
  exact graphSheafTestChangeIso_id_of_eq I (NaiveOrthogonal.globalPullback (𝟙 X))
    (coefficientGlobalPullback_id X) X.left.toSpecΓ _

/-- GlobalPullback gives the same canonical whole tensor-carrier unit on every X. -/
theorem canonicalCarrierSheafTestChangeIso_id
    (X : Over (NaiveOrthogonal.Base (A := k))) :
    canonicalCarrierSheafTestChangeIso (V := V) (𝟙 X) =
      (testPullbackIdIso X.left).app
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) := by
  unfold canonicalCarrierSheafTestChangeIso
  exact carrierSheafTestChangeIso_id_of_eq (NaiveOrthogonal.globalPullback (𝟙 X))
    (coefficientGlobalPullback_id X) X.left.toSpecΓ _

/-- GlobalPullback gives the OLD canonical quotient unit at every rank and X. -/
theorem canonicalQuotientSheafTestChangeIso_id
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (J : Type) [Fintype J] [DecidableEq J] :
    canonicalQuotientSheafTestChangeIso (J := J) (𝟙 X) =
      (testPullbackIdIso X.left).app
        (pulledQuotientSheaf (J := J) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) := by
  exact canonicalGraphSheafTestChangeIso_id X J

end LocalDensityMass.SubspaceGraphChart
