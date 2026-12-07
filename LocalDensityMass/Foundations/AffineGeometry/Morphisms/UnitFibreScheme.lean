import LocalDensityMass.Foundations.AffineGeometry.Morphisms.UnitFibreLocalization
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The whole augmented-coordinate quotient is the scheme unit pullback.
All maps, including both projections and the rational unit, are retained.
No reducedness, flatness, smoothness or dimension certificate is an input. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace LocalDensityMass.UnitFibreScheme
universe u
variable {k C B : Type u} [Field k] [CommRing C] [CommRing B]
  [Algebra k C] [Algebra k B]
variable (ε : C →ₐ[k] k) (f : C →ₐ[k] B)

abbrev Ideal : Ideal B := (RationalIdentity.pointIdeal ε).map f.toRingHom
abbrev Ring := B ⧸ Ideal ε f

/-- The entire quotient square is the scalar-valued unit equation. -/
theorem square : (Ideal.Quotient.mkₐ k (Ideal ε f)).comp f =
    (Algebra.ofId k (Ring ε f)).comp ε :=
  (RationalIdentity.unitFibre_condition_iff ε f _).mpr (by
    intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb)

/-- The whole quotient is a pushout of the coordinate maps, on all rings. -/
theorem isPushout : IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom ε.toRingHom)
    (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f)))
    (CommRingCat.ofHom (algebraMap k (Ring ε f))) := by
  let w : CommSq (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom ε.toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f)))
      (CommRingCat.ofHom (algebraMap k (Ring ε f))) := ⟨by
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom (square ε f)⟩
  apply IsPushout.of_isColimit' w
  apply PushoutCocone.isColimitAux'
  intro s
  have hI : Ideal ε f ≤ RingHom.ker s.inl.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    have h := congrArg (fun g : CommRingCat.of C ⟶ s.pt => g c) s.condition
    change s.inl (f c) = s.inr (ε c) at h
    change ε c = 0 at hc
    change s.inl (f c) = 0
    rw [h, hc, map_zero]
  refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift _ s.inl.hom hI), ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := congrArg (fun g : CommRingCat.of C ⟶ s.pt => g (algebraMap k C a)) s.condition
    change s.inl (f (algebraMap k C a)) = s.inr (ε (algebraMap k C a)) at h
    rw [f.commutes, ε.commutes] at h
    exact h
  · intro m hleft _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun g : CommRingCat.of B ⟶ s.pt => g b) hleft

/-- The quotient spectrum, with its maps, is the whole scheme unit fibre. -/
theorem isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Ring ε f))))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) (Spec.map (CommRingCat.ofHom ε.toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout ε f)

/-- Canonical whole scheme isomorphism to the categorical unit pullback. -/
def schemeIso : Spec (CommRingCat.of (Ring ε f)) ≅
    pullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom ε.toRingHom)) := (isPullback ε f).isoPullback

@[reassoc] theorem schemeIso_hom_fst : (schemeIso ε f).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f))) :=
  (isPullback ε f).isoPullback_hom_fst

@[reassoc] theorem schemeIso_hom_snd : (schemeIso ε f).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap k (Ring ε f))) :=
  (isPullback ε f).isoPullback_hom_snd

@[reassoc] theorem schemeIso_inv_fst : (schemeIso ε f).inv ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f))) = pullback.fst _ _ := by
  rw [← schemeIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc] theorem schemeIso_inv_snd : (schemeIso ε f).inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (Ring ε f))) = pullback.snd _ _ := by
  rw [← schemeIso_hom_snd, Iso.inv_hom_id_assoc]

section RetainedPullback
variable {P : Scheme.{u}} (i : P ⟶ Spec (CommRingCat.of B))
  (p : P ⟶ Spec (CommRingCat.of k))
  (hp : IsPullback i p (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Spec.map (CommRingCat.ofHom ε.toRingHom)))

/-- The same whole quotient compares to ANY retained unit-pullback diagram. -/
def comparisonIso : Spec (CommRingCat.of (Ring ε f)) ≅ P :=
  (isPullback ε f).isoIsPullback _ _ hp

@[reassoc] theorem comparisonIso_hom_fst : (comparisonIso ε f i p hp).hom ≫ i =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f))) :=
  IsPullback.isoIsPullback_hom_fst _ _ (isPullback ε f) hp

@[reassoc] theorem comparisonIso_hom_snd : (comparisonIso ε f i p hp).hom ≫ p =
    Spec.map (CommRingCat.ofHom (algebraMap k (Ring ε f))) :=
  IsPullback.isoIsPullback_hom_snd _ _ (isPullback ε f) hp

@[reassoc] theorem comparisonIso_inv_fst : (comparisonIso ε f i p hp).inv ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal ε f))) = i :=
  IsPullback.isoIsPullback_inv_fst _ _ (isPullback ε f) hp

@[reassoc] theorem comparisonIso_inv_snd : (comparisonIso ε f i p hp).inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (Ring ε f))) = p :=
  IsPullback.isoIsPullback_inv_snd _ _ (isPullback ε f) hp

end RetainedPullback

variable (η : B →ₐ[k] k) (hf : η.comp f = ε)

abbrev counit : Ring ε f →ₐ[k] k :=
  RationalIdentity.quotientCounit η (Ideal ε f) (RationalIdentity.unitFibreIdeal_le η ε f hf)

/-- The quotient unit retains every source coefficient. -/
theorem counit_square : (counit ε f η hf).comp (Ideal.Quotient.mkₐ k (Ideal ε f)) = η := by
  apply AlgHom.ext
  intro b
  rfl

include hf in
/-- The units give a point of the scheme pullback. -/
theorem unit_square : Spec.map (CommRingCat.ofHom η.toRingHom) ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom ε.toRingHom) := by
  rw [← Spec.map_comp]
  exact congrArg (fun g : C →ₐ[k] k => Spec.map (CommRingCat.ofHom g.toRingHom)) hf

/-- The whole scheme isomorphism preserves the rational unit, not a label. -/
theorem schemeIso_unit : Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) ≫
    (schemeIso ε f).hom =
      pullback.lift (Spec.map (CommRingCat.ofHom η.toRingHom)) (𝟙 _)
        (by simpa only [Category.id_comp] using unit_square ε f η hf) := by
  apply pullback.hom_ext
  · rw [Category.assoc, schemeIso_hom_fst, pullback.lift_fst, ← Spec.map_comp]
    exact congrArg (fun g : B →ₐ[k] k => Spec.map (CommRingCat.ofHom g.toRingHom))
      (counit_square ε f η hf)
  · rw [Category.assoc, schemeIso_hom_snd, pullback.lift_snd, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((counit ε f η hf).toRingHom.comp
      (algebraMap k (Ring ε f)))) = 𝟙 _
    have h : (counit ε f η hf).toRingHom.comp (algebraMap k (Ring ε f)) = RingHom.id k := by
      ext a
      exact (counit ε f η hf).commutes a
    rw [h]
    exact Spec.map_id _

/-- The inverse whole scheme map retains the same rational unit. -/
theorem schemeIso_inv_unit :
    pullback.lift (Spec.map (CommRingCat.ofHom η.toRingHom)) (𝟙 _)
      (by simpa only [Category.id_comp] using unit_square ε f η hf) ≫ (schemeIso ε f).inv =
        Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) := by
  rw [← schemeIso_unit, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The quotient-unit stalk has the point localization as its ring. -/
def pointStalkEquiv : RationalIdentity.PointRing (counit ε f η hf) ≃+*
    (Spec (CommRingCat.of (Ring ε f))).presheaf.stalk
      (⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩ : PrimeSpectrum (Ring ε f)) :=
  (StructureSheaf.stalkIso (Ring ε f)
    ⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩).toRingEquiv

/-- Every quotient coefficient is its germ under the stalk comparison. -/
theorem pointStalkEquiv_coefficient (q : Ring ε f) :
    pointStalkEquiv ε f η hf (algebraMap (Ring ε f) _ q) =
      (StructureSheaf.toStalk (Ring ε f)
        ⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩) q :=
  (StructureSheaf.stalkIso (Ring ε f)
    ⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩).commutes q

/-- Whole local fibre quotient to its quotient-scheme stalk, retaining
both ring maps. No dimension or regularity equation is supplied. -/
def localFibreStalkEquiv :
    (RationalIdentity.PointRing η ⧸ (IsLocalRing.maximalIdeal (RationalIdentity.PointRing ε)).map
      (RationalIdentity.comparison ε η f hf).toRingHom) ≃+*
    (Spec (CommRingCat.of (Ring ε f))).presheaf.stalk
      (⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩ : PrimeSpectrum (Ring ε f)) :=
  (RationalIdentity.unitFibreLocalEquiv η ε f hf).toRingEquiv.trans (pointStalkEquiv ε f η hf)

/-- The base-field unit as the unique zero prime of its spectrum. -/
def fieldPoint : Spec (CommRingCat.of k) := ⟨⊥, inferInstance⟩

/-- The quotient counit sends the field point to its exact kernel prime. -/
theorem counit_fieldPoint : Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom)
    (fieldPoint (k := k)) =
      (⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩ : PrimeSpectrum (Ring ε f)) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro q
  rfl

/-- The isomorphism sends the quotient kernel prime to the pullback unit. -/
theorem schemeIso_unitPoint : (schemeIso ε f).hom
    (⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩ : PrimeSpectrum (Ring ε f)) =
      pullback.lift (Spec.map (CommRingCat.ofHom η.toRingHom)) (𝟙 _)
        (by simpa only [Category.id_comp] using unit_square ε f η hf) (fieldPoint (k := k)) := by
  have h := congrArg (fun g : Spec (CommRingCat.of k) ⟶ _ => g (fieldPoint (k := k)))
    (schemeIso_unit ε f η hf)
  change (schemeIso ε f).hom
    (Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) (fieldPoint (k := k))) = _ at h
  rw [counit_fieldPoint] at h
  exact h

/-- Whole local fibre quotient to the canonical pullback stalk at its
unit, before any dimension inference. The inverse is the stalk map. -/
def pullbackUnitStalkEquiv :
    (RationalIdentity.PointRing η ⧸ (IsLocalRing.maximalIdeal (RationalIdentity.PointRing ε)).map
      (RationalIdentity.comparison ε η f hf).toRingHom) ≃+*
    (pullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom ε.toRingHom))).presheaf.stalk
      (pullback.lift (Spec.map (CommRingCat.ofHom η.toRingHom)) (𝟙 _)
        (by simpa only [Category.id_comp] using unit_square ε f η hf) (fieldPoint (k := k))) := by
  let q : Spec (CommRingCat.of (Ring ε f)) :=
    ⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩
  let e := (asIso ((schemeIso ε f).hom.stalkMap q)).commRingCatIsoToRingEquiv
  exact (localFibreStalkEquiv ε f η hf).trans (e.symm.trans
    ((pullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom ε.toRingHom))).presheaf.stalkCongr
        (.of_eq (schemeIso_unitPoint ε f η hf))).commRingCatIsoToRingEquiv)

section RetainedUnit
variable {P : Scheme.{u}} (i : P ⟶ Spec (CommRingCat.of B))
  (p : P ⟶ Spec (CommRingCat.of k))
  (hp : IsPullback i p (Spec.map (CommRingCat.ofHom f.toRingHom))
    (Spec.map (CommRingCat.ofHom ε.toRingHom)))
  (u : Spec (CommRingCat.of k) ⟶ P)
  (hu : u ≫ i = Spec.map (CommRingCat.ofHom η.toRingHom)) (hup : u ≫ p = 𝟙 _)

include hu hup in
/-- Both retained projection laws identify the given unit, without
receiving a model, dimension or new group structure. -/
theorem comparisonIso_unit :
    Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) ≫
      (comparisonIso ε f i p hp).hom = u := by
  apply hp.hom_ext
  · rw [Category.assoc, comparisonIso_hom_fst, hu, ← Spec.map_comp]
    exact congrArg (fun g : B →ₐ[k] k => Spec.map (CommRingCat.ofHom g.toRingHom))
      (counit_square ε f η hf)
  · rw [Category.assoc, comparisonIso_hom_snd, hup, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((counit ε f η hf).toRingHom.comp
      (algebraMap k (Ring ε f)))) = 𝟙 _
    have h : (counit ε f η hf).toRingHom.comp (algebraMap k (Ring ε f)) = RingHom.id k := by
      ext a
      exact (counit ε f η hf).commutes a
    rw [h]
    exact Spec.map_id _

include hu hup in
/-- The inverse keeps that same unit. -/
theorem comparisonIso_inv_unit : u ≫ (comparisonIso ε f i p hp).inv =
    Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) := by
  rw [← comparisonIso_unit ε f η hf i p hp u hu hup,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

include hu hup in
/-- The kernel prime maps to the retained unit point. -/
theorem comparisonIso_unitPoint : (comparisonIso ε f i p hp).hom
    (⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩ : PrimeSpectrum (Ring ε f)) =
      u (fieldPoint (k := k)) := by
  have h := congrArg (fun g : Spec (CommRingCat.of k) ⟶ P => g (fieldPoint (k := k)))
    (comparisonIso_unit ε f η hf i p hp u hu hup)
  change (comparisonIso ε f i p hp).hom
    (Spec.map (CommRingCat.ofHom (counit ε f η hf).toRingHom) (fieldPoint (k := k))) = _ at h
  rw [counit_fieldPoint] at h
  exact h

/-- The exact local fibre quotient is the retained pullback-unit stalk.
Only the pullback and its two unit equations are inputs. -/
def retainedUnitStalkEquiv :
    (RationalIdentity.PointRing η ⧸ (IsLocalRing.maximalIdeal (RationalIdentity.PointRing ε)).map
      (RationalIdentity.comparison ε η f hf).toRingHom) ≃+*
      P.presheaf.stalk (u (fieldPoint (k := k))) := by
  let q : Spec (CommRingCat.of (Ring ε f)) :=
    ⟨RationalIdentity.pointIdeal (counit ε f η hf), inferInstance⟩
  let e := (asIso ((comparisonIso ε f i p hp).hom.stalkMap q)).commRingCatIsoToRingEquiv
  exact (localFibreStalkEquiv ε f η hf).trans (e.symm.trans
    (P.presheaf.stalkCongr (.of_eq (comparisonIso_unitPoint ε f η hf i p hp u hu hup))).commRingCatIsoToRingEquiv)

end RetainedUnit

end LocalDensityMass.UnitFibreScheme
