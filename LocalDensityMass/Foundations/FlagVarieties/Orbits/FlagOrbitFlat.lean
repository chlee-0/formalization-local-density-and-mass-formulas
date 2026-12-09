import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitScheme
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagSeparated
import LocalDensityMass.Foundations.FlatDescent.HomogeneousOrbitFlatOpen

/-! Whole translations and an own-target flat open for the orbit projection. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineMorphismFlatOpen

/-- The old integral chart and localized basis work for an affine MORPHISM
into a nonempty reduced Noetherian Scheme. No target group or affine target is required. -/
theorem exists_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [LocallyOfFiniteType f] [IsNoetherian Y] [IsReduced Y] [Nonempty Y] :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ Flat (pullback.fst V.ι f) := by
  obtain ⟨V,_,hI,hD,hN⟩ := IntegralAffineTarget.exists_domain Y
  letI := hD
  letI := hN
  let B : Type u := Γ(Y,V.1)
  let R : Type u := Γ(X,f ⁻¹ᵁ V.1)
  have hA : IsAffineOpen (f ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage _ V.2
  letI : Algebra B R := (f.appLE V.1 (f ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  letI : Algebra.FiniteType B R := RingHom.finiteType_algebraMap.mp
    (f.finiteType_appLE V.2 hA le_rfl)
  obtain ⟨g,o,hdata⟩ := LocalizedStandardBasis.own_basis B R (FractionRing B)
  letI := o
  obtain ⟨_,_,s,p,a,ha,_,_,_,_,_,_,_,_,_,_,Q,_,_,_,_,_,_,_,_,b,_,_,hFlat⟩ := hdata
  have hW : (Y.basicOpen a : Set Y).Nonempty := by
    by_contra he
    exact ha ((basicOpen_eq_bot_iff a).mp
      ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp he))
  exact ⟨_,hW,AffineBasicOpenFlatness.flat_basicOpen_pullback f V.2 hA a hFlat⟩

end LocalDensityMass.AffineMorphismFlatOpen

namespace LocalDensityMass.ReducedLocallyClosedImage
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (h : IsLocallyClosed (Set.range f))

/-- A whole reduced-source morphism whose entire image lies in the image
has a lift into its existing reduced locally closed Scheme. -/
def lift {T : Scheme.{u}} [IsReduced T] (g : T ⟶ Y)
    (hg : Set.range g ⊆ Set.range f) : T ⟶ object f h :=
  let hc : Set.range g ⊆ ((ReducedOrbitClosure.ideal f).support : Set Y) := by
    simpa [ReducedOrbitClosure.ideal] using hg.trans subset_closure
  let a : T ⟶ ReducedOrbitClosure.object f := ReducedOrbitClosure.lift g (ReducedOrbitClosure.ideal f) hc
  IsOpenImmersion.lift (openPart f h).ι a (by
    rintro _ ⟨t,rfl⟩
    rw [Scheme.Opens.range_ι]
    change ReducedOrbitClosure.inclusion f (a t) ∈ coborder (Set.range f)
    have he := congrArg (fun b : T ⟶ Y => b t)
      (ReducedOrbitClosure.lift_ι g (ReducedOrbitClosure.ideal f) hc)
    change ReducedOrbitClosure.inclusion f (a t) = g t at he
    rw [he]
    exact subset_coborder (hg (Set.mem_range_self t)))

@[reassoc (attr := simp)]
theorem lift_inclusion {T : Scheme.{u}} [IsReduced T] (g : T ⟶ Y)
    (hg : Set.range g ⊆ Set.range f) : lift f h g hg ≫ inclusion f h = g := by
  let hc : Set.range g ⊆ ((ReducedOrbitClosure.ideal f).support : Set Y) := by
    simpa [ReducedOrbitClosure.ideal] using hg.trans subset_closure
  let a : T ⟶ ReducedOrbitClosure.object f := ReducedOrbitClosure.lift g (ReducedOrbitClosure.ideal f) hc
  have hopen : lift f h g hg ≫ (openPart f h).ι = a := IsOpenImmersion.lift_fac _ _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ ReducedOrbitClosure.inclusion f) hopen).trans
      (ReducedOrbitClosure.lift_ι g (ReducedOrbitClosure.ideal f) hc))

/-- Exact inverse-image stability follows from the whole ambient Iso. -/
theorem inverse_image_stable (b : Y ≅ Y) (hb : b.hom '' Set.range f = Set.range f) :
    b.inv '' Set.range f = Set.range f := by
  have he : b.inv '' (b.hom '' Set.range f) = Set.range f := by
    rw [← Set.image_comp]
    have hi : (b.inv ∘ b.hom) = id :=
      funext fun y => congrArg (fun t : Y ⟶ Y => t y) b.hom_inv_id
    rw [hi,Set.image_id]
  rwa [hb] at he

/-- Both regular arrows restrict to the same image Scheme. -/
def translationIso (b : Y ≅ Y) (hb : b.hom '' Set.range f = Set.range f) :
    object f h ≅ object f h := by
  letI := object_reduced f h
  have hm : Set.range (inclusion f h ≫ b.hom) ⊆ Set.range f := by
    simpa only [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,inclusion_range] using hb.le
  have hi : Set.range (inclusion f h ≫ b.inv) ⊆ Set.range f := by
    simpa only [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,inclusion_range] using
      (inverse_image_stable f b hb).le
  exact {
    hom := lift f h (inclusion f h ≫ b.hom) hm
    inv := lift f h (inclusion f h ≫ b.inv) hi
    hom_inv_id := by
      apply test_ext f h
      simp only [Category.assoc,lift_inclusion,Category.id_comp]
      rw [← Category.assoc,lift_inclusion,Category.assoc,b.hom_inv_id,Category.comp_id]
    inv_hom_id := by
      apply test_ext f h
      simp only [Category.assoc,lift_inclusion,Category.id_comp]
      rw [← Category.assoc,lift_inclusion,Category.assoc,b.inv_hom_id,Category.comp_id] }

/-- Both whole ambient triangles, including the inverse regular map. -/
theorem translationIso_inclusions (b : Y ≅ Y) (hb : b.hom '' Set.range f = Set.range f) :
    (translationIso f h b hb).hom ≫ inclusion f h = inclusion f h ≫ b.hom ∧
    (translationIso f h b hb).inv ≫ inclusion f h = inclusion f h ≫ b.inv := by
  dsimp only [translationIso]
  exact ⟨lift_inclusion _ _ _ _,lift_inclusion _ _ _ _⟩

/-- Whole source-target equivariance descends by Mono cancellation. -/
theorem projection_equivariant [IsReduced X] (a : X ≅ X) (b : Y ≅ Y)
    (hb : b.hom '' Set.range f = Set.range f) (heq : a.hom ≫ f = f ≫ b.hom) :
    a.hom ≫ projection f h = projection f h ≫ (translationIso f h b hb).hom := by
  apply test_ext f h
  rw [Category.assoc,projection_inclusion,Category.assoc,
    (translationIso_inclusions f h b hb).1,← Category.assoc,projection_inclusion]
  exact heq

end LocalDensityMass.ReducedLocallyClosedImage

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

variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (Module.finrank K (s.get t))) ⊕ (Fin (Module.finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))



attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group

/-- Same orbit image is separated over the same base field. -/
theorem quotientFieldFlagOrbitScheme_separated
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsSeparated (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom := by
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  letI : IsImmersion i.left := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs q
  letI := L.quotientFieldFiniteFlag_separated D m hm K s
  rw [← i.w]
  infer_instance

/-- The projection is an affine morphism, without asserting that its target is affine. -/
theorem quotientFieldFlagOrbitProjection_affine
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsAffineHom (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := L.quotientFieldFlagOrbitScheme_separated D m hm K s bs q
  have hc : IsAffineHom ((L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ≫
      (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom) := by
    rw [(L.quotientFieldFlagOrbitProjection D m hm K s bs q).w]
    infer_instance
  exact IsAffineHom.of_comp
    (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
    (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom

/-- Unit supplies a point of THIS orbit image. -/
theorem quotientFieldFlagOrbitScheme_nonempty
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Nonempty (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
  ⟨(L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
    ((1 : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K).left
      (IsLocalRing.closedPoint K))⟩

/-- An nonempty flat open for the whole projection, with entire preimage flatness. -/
theorem quotientFieldFlagOrbitProjection_flat_open
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ∃ V : (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left.Opens,
      (V : Set (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left).Nonempty ∧
      Flat (pullback.fst V.ι (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left) := by
  letI := L.quotientFieldFlagOrbitProjection_affine D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_locallyFiniteType D m hm K s bs q
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).2.1
  letI := L.quotientFieldFlagOrbitScheme_reduced D m hm K s bs q
  letI := L.quotientFieldFlagOrbitScheme_nonempty D m hm K s bs q
  exact AffineMorphismFlatOpen.exists_open _

/-- The same old whole regular Scheme Iso restricts to THIS image over K. -/
def quotientFieldFlagOrbitTranslationIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (g : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    L.quotientFieldFlagOrbitScheme D m hm K s bs q ≅
      L.quotientFieldFlagOrbitScheme D m hm K s bs q := by
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  let b := L.quotientFieldFlagClosedRegularIso D m hm K s g
  let e := ReducedLocallyClosedImage.translationIso
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)
    ((Over.forget _).mapIso b)
    (L.quotientFieldFlagClosedOrbitMap_image_stable D m hm K s bs q g)
  have he : e.hom ≫ i.left = i.left ≫ b.hom.left :=
    (ReducedLocallyClosedImage.translationIso_inclusions _ _ _ _).1
  refine Over.isoMk e ?_
  calc
    _ = e.hom ≫ (i.left ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom) :=
      congrArg (fun t => e.hom ≫ t) i.w.symm
    _ = (e.hom ≫ i.left) ≫ _ := (Category.assoc _ _ _).symm
    _ = (i.left ≫ b.hom.left) ≫ _ := congrArg (fun t => t ≫ _) he
    _ = i.left ≫ (b.hom.left ≫ _) := Category.assoc _ _ _
    _ = i.left ≫ (L.quotientFieldFiniteFlagSpace D m hm K s).hom :=
      congrArg (fun t => i.left ≫ t) b.hom.w
    _ = _ := i.w

/-- Both whole ambient triangles retain the old forward and inverse regular morphisms. -/
theorem quotientFieldFlagOrbitTranslationIso_inclusions
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (g : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q g).hom ≫
        L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q ≫
        (L.quotientFieldFlagClosedRegularIso D m hm K s g).hom ∧
    (L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q g).inv ≫
        L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q ≫
        (L.quotientFieldFlagClosedRegularIso D m hm K s g).inv := by
  have h := ReducedLocallyClosedImage.translationIso_inclusions
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)
    ((Over.forget _).mapIso (L.quotientFieldFlagClosedRegularIso D m hm K s g))
    (L.quotientFieldFlagClosedOrbitMap_image_stable D m hm K s bs q g)
  exact ⟨Over.OverMorphism.ext h.1,Over.OverMorphism.ext h.2⟩

/-- Whole left translation equivariance for the exact new projection. -/
theorem quotientFieldFlagOrbitProjection_equivariant
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (g : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (RepresentationProjectiveCharts.orbitSourceTranslation
      (L.quotientFieldAmbientConnectedObject D m hm K) g).hom ≫
      L.quotientFieldFlagOrbitProjection D m hm K s bs q =
    L.quotientFieldFlagOrbitProjection D m hm K s bs q ≫
      (L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q g).hom := by
  apply L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q
  rw [Category.assoc,quotientFieldFlagOrbitProjection_inclusion,Category.assoc,
    (L.quotientFieldFlagOrbitTranslationIso_inclusions D m hm K s bs q g).1,
    ← Category.assoc,quotientFieldFlagOrbitProjection_inclusion]
  exact L.quotientFieldFlagClosedOrbitMap_equivariant D m hm K s bs q g

/-- SpecK lifts give transitivity on THIS orbit image's K-points. -/
theorem quotientFieldFlagOrbitTranslation_transitive
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (p r : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    ∃ g : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      p ≫ (L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q g).hom = r := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  obtain ⟨a,ha⟩ := L.quotientFieldFlagOrbitProjection_point_lift D m hm K s bs q p
  obtain ⟨b,hb⟩ := L.quotientFieldFlagOrbitProjection_point_lift D m hm K s bs q r
  refine ⟨b*a⁻¹,?_⟩
  rw [← ha,← hb,Category.assoc,
    ← L.quotientFieldFlagOrbitProjection_equivariant D m hm K s bs,
    ← Category.assoc,ConstructibleOrbitOpen.translation_value,inv_mul_cancel_right]

/-- Flatness of the whole orbit projection, with NO supplied geometric premise. -/
theorem quotientFieldFlagOrbitProjection_flat
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Flat (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).1
  obtain ⟨V,hV,hflat⟩ := L.quotientFieldFlagOrbitProjection_flat_open D m hm K s bs q
  letI : Nonempty V.toScheme := nonempty_subtype.mpr hV
  letI := hflat
  exact HomogeneousOrbitFlatOpen.flat_of_open
    (L.quotientFieldFlagOrbitProjection D m hm K s bs q)
    (RepresentationProjectiveCharts.orbitSourceTranslation (L.quotientFieldAmbientConnectedObject D m hm K))
    (L.quotientFieldFlagOrbitTranslationIso D m hm K s bs q)
    (L.quotientFieldFlagOrbitProjection_equivariant D m hm K s bs q)
    (L.quotientFieldFlagOrbitTranslation_transitive D m hm K s bs q) V.ι

/-- Affine faithfully flat finite-presentation projection. No smooth stabilizer premise. -/
theorem quotientFieldFlagOrbitProjection_fppf
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsAffineHom (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ∧
    Flat (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ∧
    Surjective (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ∧
    LocallyOfFinitePresentation (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ∧
    QuasiCompact (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left :=
  ⟨L.quotientFieldFlagOrbitProjection_affine D m hm K s bs q,
    L.quotientFieldFlagOrbitProjection_flat D m hm K s bs q,
    L.quotientFieldFlagOrbitProjection_surjective D m hm K s bs q,
    L.quotientFieldFlagOrbitProjection_geometry D m hm K s bs q⟩

/-- The projection is open on the entire orbit image. -/
theorem quotientFieldFlagOrbitProjection_open
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsOpenMap (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := L.quotientFieldFlagOrbitProjection_flat D m hm K s bs q
  letI := (L.quotientFieldFlagOrbitProjection_geometry D m hm K s bs q).1
  exact (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left.isOpenMap

/-- Every scheme test has a faithfully flat finite-presentation cover
with a whole H lift and the structural triangle. -/
theorem quotientFieldFlagOrbitProjection_cover_lift
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left) :
    let p := (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
    IsAffineHom (pullback.snd p t) ∧ Flat (pullback.snd p t) ∧
    Surjective (pullback.snd p t) ∧ LocallyOfFinitePresentation (pullback.snd p t) ∧
    QuasiCompact (pullback.snd p t) ∧ pullback.fst p t ≫ p = pullback.snd p t ≫ t := by
  let h := L.quotientFieldFlagOrbitProjection_fppf D m hm K s bs q
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2.1
  letI := h.2.2.2.2
  letI : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) :=
    isAffineHom_isStableUnderBaseChange
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) (IsPullback.of_hasPullback _ _) h.1,
    inferInstance,inferInstance,inferInstance,inferInstance,pullback.condition⟩

/-- Whole right multiplication by the same stabilizer coequalizes the projection. -/
theorem quotientFieldFlagOrbitProjection_right_invariant
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitProjection D m hm K s bs q =
    fst _ _ ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q := by
  apply L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q
  rw [Category.assoc,quotientFieldFlagOrbitProjection_inclusion,Category.assoc,
    quotientFieldFlagOrbitProjection_inclusion]
  exact L.quotientFieldFlagOrbit_right_invariant D m hm K s bs q

/-- Whole categorical regular and effective epimorphism over the same K. -/
theorem quotientFieldFlagOrbitProjection_effectiveEpi
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsRegularEpi (L.quotientFieldFlagOrbitProjection D m hm K s bs q) ∧
    EffectiveEpi (L.quotientFieldFlagOrbitProjection D m hm K s bs q) := by
  letI := L.quotientFieldFlagOrbitProjection_affine D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_flat D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_surjective D m hm K s bs q
  exact ⟨AffineCoverMorphismDescent.isRegularEpi _,AffineCoverMorphismDescent.effectiveEpi _⟩

/-- Every invariant whole map into ANY Scheme over K has a UNIQUE quotient factor. -/
theorem quotientFieldFlagOrbitQuotient_exists_unique
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (f : L.quotientFieldAmbientConnectedObject D m hm K ⟶ Z)
    (hf : RightInvariantAffine.action
        (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q) ≫ f =
      fst _ _ ≫ f) :
    ∃! a : L.quotientFieldFlagOrbitScheme D m hm K s bs q ⟶ Z,
      L.quotientFieldFlagOrbitProjection D m hm K s bs q ≫ a = f := by
  letI := L.quotientFieldFlagOrbitProjection_affine D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_flat D m hm K s bs q
  letI := L.quotientFieldFlagOrbitProjection_surjective D m hm K s bs q
  apply AffineCoverMorphismDescent.exists_unique_factor _ f
  intro T a b hab
  have hpair : pullback.fst
        (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q)
        (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) ≫ f =
      pullback.snd _ _ ≫ f := by
    apply (cancel_epi (L.quotientFieldFlagOrbitKernelPairIso D m hm K s bs q).hom).mp
    have hh := L.quotientFieldFlagOrbitKernelPairIso_hom_projections D m hm K s bs q
    simpa only [← Category.assoc,hh.1,hh.2] using hf.symm
  have ho : a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q =
      b ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q := by
    have hh := congrArg (fun t => t ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) hab
    simpa only [Category.assoc,quotientFieldFlagOrbitProjection_inclusion] using hh
  have hh := congrArg (fun t => pullback.lift a b ho ≫ t) hpair
  simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using hh

/-- The whole right-stabilizer cofork. -/
def quotientFieldFlagOrbitQuotientCofork
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Cofork
      (fst (L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q))
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)) :=
  Cofork.ofπ (L.quotientFieldFlagOrbitProjection D m hm K s bs q)
    (L.quotientFieldFlagOrbitProjection_right_invariant D m hm K s bs q).symm

/-- The orbit image Scheme represents the categorical quotient by the whole stabilizer. -/
def quotientFieldFlagOrbitQuotientCoforkIsColimit
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsColimit (L.quotientFieldFlagOrbitQuotientCofork D m hm K s bs q) := by
  refine Cofork.IsColimit.mk' _ (fun c => ?_)
  let h := L.quotientFieldFlagOrbitQuotient_exists_unique D m hm K s bs q c.π c.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

/-- Entire Over pullbacks retain affine faithfully flat finite-presentation geometry. -/
theorem quotientFieldFlagOrbitProjection_baseChange
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {T : Over (NaiveOrthogonal.Base (A := K))}
    (t : T ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    let p := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    IsAffineHom (pullback.snd p t).left ∧ Flat (pullback.snd p t).left ∧
    Surjective (pullback.snd p t).left ∧ LocallyOfFinitePresentation (pullback.snd p t).left ∧
    QuasiCompact (pullback.snd p t).left := by
  let p := L.quotientFieldFlagOrbitProjection D m hm K s bs q
  have hs : IsPullback (pullback.fst p t).left (pullback.snd p t).left p.left t.left :=
    (IsPullback.of_hasPullback p t).map (Over.forget _)
  letI : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) := isAffineHom_isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Flat.{u}) := Flat.isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u}) := Surjective.instIsStableUnderBaseChangeScheme
  letI : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFinitePresentation.{u}) :=
    locallyOfFinitePresentation_isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@QuasiCompact.{u}) := inferInstance
  have h := L.quotientFieldFlagOrbitProjection_fppf D m hm K s bs q
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) hs h.1,
    MorphismProperty.of_isPullback (P := @Flat.{u}) hs h.2.1,
    MorphismProperty.of_isPullback (P := @Surjective.{u}) hs h.2.2.1,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation.{u}) hs h.2.2.2.1,
    MorphismProperty.of_isPullback (P := @QuasiCompact.{u}) hs h.2.2.2.2⟩

/-- Every base change is again a whole regular and effective epimorphism. -/
theorem quotientFieldFlagOrbitProjection_baseChange_effectiveEpi
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    {T : Over (NaiveOrthogonal.Base (A := K))}
    (t : T ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    let p := L.quotientFieldFlagOrbitProjection D m hm K s bs q
    IsRegularEpi (pullback.snd p t) ∧ EffectiveEpi (pullback.snd p t) := by
  have h := L.quotientFieldFlagOrbitProjection_baseChange D m hm K s bs q t
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  exact ⟨AffineCoverMorphismDescent.isRegularEpi _,AffineCoverMorphismDescent.effectiveEpi _⟩

end LocalDensityMass.BasedLattice
