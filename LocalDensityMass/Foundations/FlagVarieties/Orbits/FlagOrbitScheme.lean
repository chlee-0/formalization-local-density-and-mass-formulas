import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelFlagOrbitKernelPair
import LocalDensityMass.Foundations.GroupSchemes.ReducedOrbitClosure
import LocalDensityMass.Foundations.FlagVarieties.Orbits.FlagOrbitLocallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! The locally closed whole orbit image as a reduced Scheme.
The image immersion and surjective whole projection do not assert flatness or a quotient. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ReducedLocallyClosedImage
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (h : IsLocallyClosed (Set.range f))

/-- The canonical ambient coborder, pulled back to the reduced closure. -/
def openPart : (ReducedOrbitClosure.object f).Opens :=
  (ReducedOrbitClosure.inclusion f) ⁻¹ᵁ ⟨coborder (Set.range f),h.isOpen_coborder⟩

abbrev object : Scheme.{u} := (openPart f h).toScheme

def inclusion : object f h ⟶ Y := (openPart f h).ι ≫ ReducedOrbitClosure.inclusion f

/-- An open restriction of the closed immersion. -/
theorem inclusion_immersion : IsImmersion (inclusion f h) := by
  unfold inclusion
  infer_instance

/-- The image Scheme is reduced. The whole stabilizer is not reduced here. -/
theorem object_reduced : IsReduced (object f h) := inferInstance

/-- Exact underlying image, including all nonclosed Scheme points. -/
theorem inclusion_range : Set.range (inclusion f h) = Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have hx : ReducedOrbitClosure.inclusion f ((openPart f h).ι x) ∈
        coborder (Set.range f) := x.property
    exact mem_coborder_iff_imp.mp hx (by
      rw [← ReducedOrbitClosure.inclusion_range]
      exact Set.mem_range_self _)
  · rintro ⟨x,rfl⟩
    have hc : f x ∈ closure (Set.range f) := subset_closure (Set.mem_range_self x)
    rw [← ReducedOrbitClosure.inclusion_range] at hc
    obtain ⟨z,hz⟩ := hc
    refine ⟨⟨z,?_⟩,?_⟩
    · change ReducedOrbitClosure.inclusion f z ∈ coborder (Set.range f)
      rw [hz]
      exact subset_coborder (Set.mem_range_self x)
    · exact hz

variable [IsReduced X]

/-- Open lift of the whole reduced-factor through the closed closure. -/
def projection : X ⟶ object f h :=
  IsOpenImmersion.lift (openPart f h).ι (ReducedOrbitClosure.factor f) (by
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    change ReducedOrbitClosure.inclusion f (ReducedOrbitClosure.factor f x) ∈
      coborder (Set.range f)
    have hx := congrArg (fun a : X ⟶ Y => a x) (ReducedOrbitClosure.factor_inclusion f)
    change ReducedOrbitClosure.inclusion f (ReducedOrbitClosure.factor f x) = f x at hx
    rw [hx]
    exact subset_coborder (Set.mem_range_self x))

@[reassoc (attr := simp)]
theorem projection_openInclusion : projection f h ≫ (openPart f h).ι =
    ReducedOrbitClosure.factor f := IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem projection_inclusion : projection f h ≫ inclusion f h = f := by
  rw [inclusion,← Category.assoc,projection_openInclusion,ReducedOrbitClosure.factor_inclusion]

/-- The factorization remains on every Scheme test, without receiver reducedness. -/
theorem projection_on_tests {T : Scheme.{u}} (a : T ⟶ X) :
    (a ≫ projection f h) ≫ inclusion f h = a ≫ f := by
  rw [Category.assoc,projection_inclusion]

omit [IsReduced X] in
/-- The immersion detects equality on arbitrary, possibly nonreduced, Scheme tests. -/
theorem test_ext {T : Scheme.{u}} (a b : T ⟶ object f h)
    (hab : a ≫ inclusion f h = b ≫ inclusion f h) : a = b := by
  letI := inclusion_immersion f h
  exact (cancel_mono (inclusion f h)).mp hab

theorem projection_unique (a : X ⟶ object f h) (ha : a ≫ inclusion f h = f) :
    a = projection f h := test_ext f h a _ (ha.trans (projection_inclusion f h).symm)

/-- Surjectivity is proved on the entire image Scheme. -/
theorem projection_surjective : Surjective (projection f h) := by
  letI := inclusion_immersion f h
  constructor
  intro y
  have hy : inclusion f h y ∈ Set.range f := by
    rw [← inclusion_range f h]
    exact Set.mem_range_self y
  obtain ⟨x,hx⟩ := hy
  refine ⟨x,?_⟩
  apply (inclusion f h).isEmbedding.injective
  have hh := congrArg (fun a : X ⟶ Y => a x) (projection_inclusion f h)
  exact hh.trans hx

/-- The whole kernel pair is unchanged by the monic immersion into the old target. -/
def kernelPairIso : pullback (projection f h) (projection f h) ≅ pullback f f where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    calc
      _ = (pullback.fst _ _ ≫ projection f h) ≫ inclusion f h := by
        rw [Category.assoc,projection_inclusion]
      _ = (pullback.snd _ _ ≫ projection f h) ≫ inclusion f h :=
        congrArg (fun a => a ≫ inclusion f h) (pullback.condition (f := projection f h) (g := projection f h))
      _ = _ := by rw [Category.assoc,projection_inclusion])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    apply test_ext f h
    simp only [Category.assoc,projection_inclusion,pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- Both whole kernel-pair arrows retain both projections. -/
theorem kernelPairIso_projections :
    (kernelPairIso f h).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (kernelPairIso f h).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (kernelPairIso f h).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (kernelPairIso f h).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,
    pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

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

/-- Reduced locally closed image over the same field, for every class. -/
abbrev quotientFieldFlagOrbitScheme
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk (ReducedLocallyClosedImage.inclusion
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q) ≫
      (L.quotientFieldFiniteFlagSpace D m hm K s).hom)

/-- The image immersion, retaining the old finite flag target. -/
def quotientFieldFlagOrbitSchemeInclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagOrbitScheme D m hm K s bs q ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s := Over.homMk _ rfl

theorem quotientFieldFlagOrbitScheme_immersion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsImmersion (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q).left :=
  ReducedLocallyClosedImage.inclusion_immersion _ _

theorem quotientFieldFlagOrbitScheme_reduced
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    IsReduced (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
  ReducedLocallyClosedImage.object_reduced _ _

/-- Exact image equality on ALL Scheme points, not just closed K-points. -/
theorem quotientFieldFlagOrbitScheme_range
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Set.range (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q).left =
      Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left :=
  ReducedLocallyClosedImage.inclusion_range _ _

/-- Whole orbit projection; reducedness is PROVED for the same H. -/
def quotientFieldFlagOrbitProjection
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldAmbientConnectedObject D m hm K ⟶
      L.quotientFieldFlagOrbitScheme D m hm K s bs q := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  refine Over.homMk (ReducedLocallyClosedImage.projection
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)) ?_
  change ReducedLocallyClosedImage.projection (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q) ≫
    (ReducedLocallyClosedImage.inclusion (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q) ≫
      (L.quotientFieldFiniteFlagSpace D m hm K s).hom) = _
  rw [← Category.assoc,ReducedLocallyClosedImage.projection_inclusion]
  exact (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).w

@[reassoc (attr := simp)]
theorem quotientFieldFlagOrbitProjection_inclusion
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    L.quotientFieldFlagOrbitProjection D m hm K s bs q ≫
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
        L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  apply Over.OverMorphism.ext
  exact ReducedLocallyClosedImage.projection_inclusion (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)

/-- Arbitrary Scheme tests retain the exact whole old classifying morphism. -/
theorem quotientFieldFlagOrbitProjection_tests
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
        a ≫ L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q := by
  rw [Category.assoc,quotientFieldFlagOrbitProjection_inclusion]

theorem quotientFieldFlagOrbitProjection_surjective
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    Surjective (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  exact ReducedLocallyClosedImage.projection_surjective (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)

/-- Whole equality of receiving arrows is detected by the immersion. -/
theorem quotientFieldFlagOrbitScheme_test_ext
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a b : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (hab : a ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
      b ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) : a = b := by
  letI := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs q
  letI : Mono (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) :=
    Over.mono_of_mono_left _
  exact (cancel_mono _).mp hab

theorem quotientFieldFlagOrbitProjection_unique
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : L.quotientFieldAmbientConnectedObject D m hm K ⟶
      L.quotientFieldFlagOrbitScheme D m hm K s bs q)
    (ha : a ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
      L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q) :
    a = L.quotientFieldFlagOrbitProjection D m hm K s bs q :=
  L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q a _
    (ha.trans (L.quotientFieldFlagOrbitProjection_inclusion D m hm K s bs q).symm)

/-- Local finite type and Noetherian/Jacobson geometry of the image. -/
theorem quotientFieldFlagOrbitScheme_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    LocallyOfFiniteType (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom ∧
    IsNoetherian (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left ∧
    JacobsonSpace (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left := by
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  letI : IsImmersion i.left := L.quotientFieldFlagOrbitScheme_immersion D m hm K s bs q
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  have hft : LocallyOfFiniteType (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom := by
    rw [← i.w]
    infer_instance
  letI := hft
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  letI : NoetherianSpace (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
    i.left.isEmbedding.isInducing.noetherianSpace
  letI : IsLocallyNoetherian (L.quotientFieldFlagOrbitScheme D m hm K s bs q).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom
  exact ⟨hft,{},LocallyOfFiniteType.jacobsonSpace
    (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom⟩

/-- Whole orbit projection is locally of finite type, without a flatness premise. -/
theorem quotientFieldFlagOrbitProjection_locallyFiniteType
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    LocallyOfFiniteType (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  have h : LocallyOfFiniteType ((L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ≫
      (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom) := by
    rw [(L.quotientFieldFlagOrbitProjection D m hm K s bs q).w]
    infer_instance
  exact locallyOfFiniteType_of_comp
    (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
    (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom

/-- Entire old H times whole stabilizer fibre is the new projection's kernel pair. -/
def quotientFieldFlagOrbitProjectionKernelPairIso
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    ((L.quotientFieldAmbientConnectedObject D m hm K) ⊗
      (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left ≅
    pullback (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left
      (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  exact L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q ≪≫
    (ReducedLocallyClosedImage.kernelPairIso
      (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
      (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)).symm

/-- Both new kernel-pair maps preserve both projections. -/
theorem quotientFieldFlagOrbitProjectionKernelPairIso_projections
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    (L.quotientFieldFlagOrbitProjectionKernelPairIso D m hm K s bs q).hom ≫ pullback.fst _ _ =
      (fst (L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left ∧
    (L.quotientFieldFlagOrbitProjectionKernelPairIso D m hm K s bs q).hom ≫ pullback.snd _ _ =
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).left ∧
    (L.quotientFieldFlagOrbitProjectionKernelPairIso D m hm K s bs q).inv ≫
      (fst (L.quotientFieldAmbientConnectedObject D m hm K)
        (L.quotientFieldFlagStabilizerFibre D m hm K s bs q)).left = pullback.fst _ _ ∧
    (L.quotientFieldFlagOrbitProjectionKernelPairIso D m hm K s bs q).inv ≫
      (RightInvariantAffine.action (L.quotientFieldFlagStabilizerInclusion D m hm K s bs q)).left =
      pullback.snd _ _ := by
  let h := L.quotientFieldFlagOrbitKernelPairSchemeIso_projections D m hm K s bs q
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.2.1
  have hk := ReducedLocallyClosedImage.kernelPairIso_projections
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)
  let e := L.quotientFieldFlagOrbitKernelPairSchemeIso D m hm K s bs q
  let k := ReducedLocallyClosedImage.kernelPairIso
    (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left
    (L.quotientFieldFlagClosedOrbitMap_image_locallyClosed D m hm K s bs q)
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (fun a => e.hom ≫ a) hk.2.2.1).trans h.1),
    (Category.assoc _ _ _).trans ((congrArg (fun a => e.hom ≫ a) hk.2.2.2).trans h.2.1),
    (Category.assoc _ _ _).trans ((congrArg (fun a => k.hom ≫ a) h.2.2.1).trans hk.1),
    (Category.assoc _ _ _).trans ((congrArg (fun a => k.hom ≫ a) h.2.2.2).trans hk.2.1)⟩

/-- Finite presentation and quasi-compactness of the whole new projection. -/
theorem quotientFieldFlagOrbitProjection_geometry
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint)) :
    LocallyOfFinitePresentation (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left ∧
    QuasiCompact (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).1
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := LocallyOfFiniteType.isLocallyNoetherian
    (L.quotientFieldAmbientConnectedObject D m hm K).hom
  letI : IsNoetherian (L.quotientFieldAmbientConnectedObject D m hm K).left := {}
  letI := (L.quotientFieldFlagOrbitScheme_geometry D m hm K s bs q).2.1
  letI := L.quotientFieldFlagOrbitProjection_locallyFiniteType D m hm K s bs q
  exact ⟨(LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance,inferInstance⟩

/-- Every Spec K point of the new image has a whole lift to the same H. -/
theorem quotientFieldFlagOrbitProjection_point_lift
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (p : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    ∃ a : SpecPoint ⟶ L.quotientFieldAmbientConnectedObject D m hm K,
      a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q = p := by
  letI := (L.quotientFieldAmbientConnected_geometry D m hm K).2.1
  letI := L.quotientFieldFlagOrbitProjection_surjective D m hm K s bs q
  apply ClosedPoints.point_lift
  rw [Set.range_eq_univ.mpr (L.quotientFieldFlagOrbitProjection D m hm K s bs q).left.surjective]
  exact Set.mem_univ _

/-- The whole stabilizer criterion is identical for the new projection on all tests. -/
theorem quotientFieldFlagOrbitProjection_stabilizer_iff
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (a : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) :
    (∃! c : X ⟶ L.quotientFieldFlagStabilizerFibre D m hm K s bs q,
      c ≫ L.quotientFieldFlagStabilizerInclusion D m hm K s bs q = a) ↔
    a ≫ L.quotientFieldFlagOrbitProjection D m hm K s bs q =
      (1 : X ⟶ L.quotientFieldAmbientConnectedObject D m hm K) ≫
        L.quotientFieldFlagOrbitProjection D m hm K s bs q := by
  rw [L.quotientFieldFlagStabilizer_lift_iff D m hm K s bs q,
    ← L.quotientFieldFlagOrbit_one D m hm K s bs q]
  constructor
  · intro h
    apply L.quotientFieldFlagOrbitScheme_test_ext D m hm K s bs q
    simpa only [Category.assoc,quotientFieldFlagOrbitProjection_inclusion] using h
  · intro h
    have hh := congrArg (fun a => a ≫
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) h
    simpa only [Category.assoc,quotientFieldFlagOrbitProjection_inclusion] using hh

end LocalDensityMass.BasedLattice
