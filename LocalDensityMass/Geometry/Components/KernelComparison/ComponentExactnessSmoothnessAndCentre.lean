import LocalDensityMass.Geometry.Components.KernelComparison.ComponentExactnessCore
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentSequenceSmoothnessAndCentre
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelUniversalSmoothness

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Topology
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] middleExactnessGGroup middleExactnessSourceRing middleExactnessSourceAlgebra middleExactnessSourceAffineGroup middleExactnessPiGAffineGroup middleExactnessPiGGroup middleExactnessHGroup middleExactnessPiHGroup middleExactnessUGroup middleExactnessPiUGroup middleExactnessG0Group middleExactnessH0Group middleExactnessFullGroup middleExactnessMiddleGroup middleExactnessRightHom middleExactnessPhiHom middleExactnessPiGHom middleExactnessPiHHom middleExactnessPiUHom middleExactnessGAffine middleExactnessGFT middleExactnessPiGFinite middleExactnessPiGFT middleExactnessPiGAffine middleExactnessPiUFinite middleExactnessPiUAffine middleExactnessG0Affine middleExactnessHAffine middleExactnessHFT middleExactnessH0Affine middleExactnessH0FT middleExactnessFullAffine middleExactnessFullFT middleExactnessMiddleClosed middleExactnessMiddleMono middleExactnessMiddleFinite middleExactnessMiddleAffine middleExactnessMiddleFT
variable (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)

include Smoothness ReductiveGroups in
private theorem componentExactIdentityResidualSurjective :
    Surjective (L.identityResidualMapToIdentity D m hm).left := by
  letI := L.quotientResidualIdentityFactor_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  letI := (L.identityRightInvariantProjection_flat_surjective D m hm).2
  rw [← L.identityRightInvariantResidualIdentityFactor_source D m hm,Over.comp_left]
  infer_instance

private theorem componentKernelComparison_closed_of_maps
    (hleft : Mono (L.reducedKernelComponentsToAmbient D m hm)) : IsClosedImmersion (L.componentKernelComparison D m hm).left := by
  letI := hleft
  haveI : Mono (L.componentKernelComparison D m hm) := by
    refine ⟨fun {X} p q h => ?_⟩
    apply (cancel_mono (L.reducedKernelComponentsToAmbient D m hm)).mp
    rw [← L.componentKernelComparison_triangle D m hm, ← Category.assoc, ← Category.assoc, h]
  haveI : IsFinite ((L.componentKernelComparison D m hm).left ≫ (L.componentSequenceKernel D m hm).hom) := by
    have h : (L.componentKernelComparison D m hm).left ≫
        (L.componentSequenceKernel D m hm).hom =
          (L.reducedKernelComponentInvariantScheme D m hm).hom := Over.w _
    rw [h]
    infer_instance
  letI : IsFinite (L.componentKernelComparison D m hm).left := IsFinite.of_comp (L.componentKernelComparison D m hm).left (L.componentSequenceKernel D m hm).hom
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance,inferInstance⟩

include Smoothness ReductiveGroups in
/-- The component comparison is a CLOSED immersion: its source is
finite over kappa and its retained categorical map is monic. -/
theorem componentKernelComparison_closed_of_smoothness_and_centre : IsClosedImmersion (L.componentKernelComparison D m hm).left := by
  exact L.componentKernelComparison_closed_of_maps D m hm
    (L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness in
private theorem componentKernelComparison_closure_points_surjective_of_maps
    (hphi : Surjective (L.identityResidualMapToIdentity D m hm).left) : Function.Surjective
    (fun p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.reducedKernelComponentInvariantScheme D m hm => p ≫ L.componentKernelComparison D m hm) := by
  intro a
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  letI : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (AlgebraicClosure κ))))
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing X) := inferInstance
  let i := GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm)
  letI : Surjective (L.residueComponentGroupMap D m).left := L.residueComponentSchemeMap_surjective D m
  obtain ⟨x,hx⟩ := AffineGeometricFinite.closure_points_surjective (L.residueComponentGroupMap D m) (a ≫ i)
  dsimp only at hx
  have hh : (x ≫ L.residualProductMap D m hm) ≫ L.residualComponentProjection D = 1 := by
    rw [Category.assoc,← L.ambientComponentsToResidual_triangle D m hm,← Category.assoc,hx,
      Category.assoc,GroupSchemeKernel.inclusion_identity,MonObj.comp_one]
  obtain ⟨h0,hh0,_⟩ := ComponentGalois.identity_allScheme_factor (K := AlgebraicClosure κ)
    (L.residualProductTarget D) X (x ≫ L.residualProductMap D m hm) hh
  let h : X ⟶ L.residualIdentityObject D := h0
  have hh : h ≫ L.residualIdentityInclusion D = x ≫ L.residualProductMap D m hm := hh0
  letI : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
    letI := L.identityKernelProjection_smooth D m hm
    infer_instance
  letI := hphi
  obtain ⟨z,hz⟩ := AffineGeometricFinite.closure_points_surjective (L.identityResidualMapToIdentity D m hm) h
  dsimp only at hz
  let za : X ⟶ L.componentResidueObject D m := z ≫ L.identityKernelInclusion D m
  have hza : za ≫ L.residualProductMap D m hm = x ≫ L.residualProductMap D m hm := by
    dsimp only [za]
    rw [Category.assoc]
    change z ≫ L.identityResidualMap D m hm = _
    rw [← L.identityResidualMapToIdentity_triangle D m hm,← Category.assoc,hz,hh]
  have hzi : za ≫ L.residueComponentGroupMap D m = 1 := by
    change (z ≫ L.identityKernelInclusion D m) ≫ L.identityPi D m = 1
    rw [Category.assoc,L.identityKernelInclusion_identity,MonObj.comp_one]
  let p : X ⟶ L.componentResidueObject D m := x * za⁻¹
  have hp : p ≫ L.residualProductMap D m hm = 1 := by
    change GroupSchemeKernel.pointHom (L.residualProductMap D m hm) X (x*za⁻¹) = 1
    rw [map_mul,map_inv]
    change (x ≫ _) * (za ≫ _)⁻¹ = 1
    rw [hza,mul_inv_cancel]
  obtain ⟨u,hup,_⟩ := L.residualReducedKernel_unique_lift_of_smoothness D m hm Smoothness X p hp
  refine ⟨u ≫ L.reducedKernelComponentProjection D m hm,?_⟩
  apply (cancel_mono i).mp
  rw [Category.assoc,L.componentKernelComparison_triangle,Category.assoc,
    L.reducedKernelComponentsToAmbient_triangle]
  change u ≫ (L.residualReducedKernelSourceInclusion D m hm ≫ L.residueComponentGroupMap D m) = _
  rw [← Category.assoc,hup]
  change GroupSchemeKernel.pointHom (L.residueComponentGroupMap D m) X (x*za⁻¹) = _
  rw [map_mul,map_inv]
  change (x ≫ _) * (za ≫ _)⁻¹ = _
  rw [hzi,inv_one,mul_one,hx]

include Smoothness ReductiveGroups in
/-- Every closure-valued point of the right component kernel
comes from same U component map, by G0/H0 correction. -/
theorem componentKernelComparison_closure_points_surjective_of_smoothness_and_centre : Function.Surjective
    (fun p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶
      L.reducedKernelComponentInvariantScheme D m hm => p ≫ L.componentKernelComparison D m hm) := by
  exact L.componentKernelComparison_closure_points_surjective_of_maps D m hm Smoothness
    (L.componentExactIdentityResidualSurjective D m hm Smoothness ReductiveGroups)

include Smoothness in
private theorem componentKernelComparison_surjective_of_maps
    (hphi : Surjective (L.identityResidualMapToIdentity D m hm).left) : Surjective (L.componentKernelComparison D m hm).left := by
  letI : JacobsonSpace (L.componentSequenceKernel D m hm).left :=
    @LocallyOfFiniteType.jacobsonSpace _ (Spec (CommRingCat.of κ))
      (L.componentSequenceKernel D m hm).hom inferInstance inferInstance
  refine ⟨ConstructibleImage.surjective_of_closed (L.componentKernelComparison D m hm).left
    (AffineGroupFlatNeighborhood.image_constructible _) ?_⟩
  intro x hx
  obtain ⟨p,z,hpz⟩ := ComponentAffine.closedPoint_lift (L.componentSequenceKernel D m hm) x hx
  obtain ⟨u,hu⟩ := L.componentKernelComparison_closure_points_surjective_of_maps D m hm Smoothness hphi p
  refine ⟨u.left z,?_⟩
  exact (congrArg (fun a => a.left z) hu).trans hpz

include Smoothness ReductiveGroups in
/-- Closure point correction covers every closed point, and the constructible image detects the entire complement. -/
theorem componentKernelComparison_surjective_of_smoothness_and_centre : Surjective (L.componentKernelComparison D m hm).left := by
  exact L.componentKernelComparison_surjective_of_maps D m hm Smoothness
    (L.componentExactIdentityResidualSurjective D m hm Smoothness ReductiveGroups)

include Smoothness in
private theorem componentKernelComparison_isIso_of_maps
    (hleft : Mono (L.reducedKernelComponentsToAmbient D m hm))
    (hphi : Surjective (L.identityResidualMapToIdentity D m hm).left) : IsIso (L.componentKernelComparison D m hm) := by
  letI := L.componentKernelComparison_closed_of_maps D m hm hleft
  letI := L.componentSequenceKernel_reduced D m hm
  letI := L.componentKernelComparison_surjective_of_maps D m hm Smoothness hphi
  letI := isIso_of_isClosedImmersion_of_surjective (L.componentKernelComparison D m hm).left
  let e : L.reducedKernelComponentInvariantScheme D m hm ≅ L.componentSequenceKernel D m hm :=
    Over.isoMk (asIso (L.componentKernelComparison D m hm).left) (Over.w _)
  have he : e.hom = L.componentKernelComparison D m hm := by ext; rfl
  rw [← he]
  infer_instance

include Smoothness ReductiveGroups in
/-- Same component comparison is an isomorphism: finite closed
immersion, whole reduced target and scheme-surjectivity. -/
theorem componentKernelComparison_isIso_of_smoothness_and_centre : IsIso (L.componentKernelComparison D m hm) := by
  exact L.componentKernelComparison_isIso_of_maps D m hm Smoothness
    (L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.componentExactIdentityResidualSurjective D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
def componentKernelIsoOfSmoothnessAndCentre : L.reducedKernelComponentInvariantScheme D m hm ≅
    L.componentSequenceKernel D m hm := by
  letI := L.componentKernelComparison_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact asIso (L.componentKernelComparison D m hm)


include Smoothness ReductiveGroups in
theorem componentKernelIso_group_of_smoothness_and_centre : IsMonHom (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
    IsMonHom (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := by
  refine ⟨L.componentKernelComparison_isMonHom D m hm,?_⟩
  letI : IsMonHom (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := L.componentKernelComparison_isMonHom D m hm
  infer_instance


include Smoothness ReductiveGroups in
/-- Every scheme test has UNIQUE middle lifts, including
nonreduced/nonaffine tests. No global right-point surjectivity is claimed. -/
theorem componentSequence_allScheme_exact_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.componentTargetObject D m) :
    p ≫ L.ambientComponentsToResidual D m hm = 1 ↔
      ∃! u : X ⟶ L.reducedKernelComponentInvariantScheme D m hm,
        u ≫ L.reducedKernelComponentsToAmbient D m hm = p := by
  letI := L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  constructor
  · intro hp
    let b := GroupSchemeKernel.lift (L.ambientComponentsToResidual D m hm) p hp
    let e := L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
    have he : (b ≫ e.inv) ≫ e.hom = b := by
      rw [Category.assoc,e.inv_hom_id,Category.comp_id]
    have hq : (b ≫ e.inv) ≫ L.reducedKernelComponentsToAmbient D m hm = p := by
      rw [← L.componentKernelComparison_triangle D m hm,← Category.assoc]
      change ((b ≫ e.inv) ≫ e.hom) ≫ _ = p
      rw [he]
      exact GroupSchemeKernel.lift_inclusion _ _ _
    refine ⟨b ≫ e.inv,hq,?_⟩
    intro u hu
    apply (cancel_mono (L.reducedKernelComponentsToAmbient D m hm)).mp
    exact hu.trans hq.symm
  · rintro ⟨u,rfl,_⟩
    rw [Category.assoc,L.componentSequence_complex,MonObj.comp_one]


include Smoothness in
/-- The right component group arrow has fppf-local lifts of every
target scheme point, without global right-point surjectivity. -/
theorem componentSequence_right_local_lifts_of_smoothness
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.residualComponentObject D) :
    ∃ (Y : Over (NaiveOrthogonal.Base (A := κ))) (s : Y ⟶ X) (u : Y ⟶ L.componentTargetObject D m),
      Flat s.left ∧ Surjective s.left ∧ LocallyOfFinitePresentation s.left ∧
        u ≫ L.ambientComponentsToResidual D m hm = s ≫ p := by
  let f := L.ambientComponentsToResidual D m hm
  exact ⟨GroupKernelPair.cover f p,GroupKernelPair.coverMap f p,GroupKernelPair.coverLift f p,
    (GroupKernelPair.cover_fppf f p (L.ambientComponentsToResidual_flat D m hm)
      (L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness)
      (L.ambientComponentsToResidual_finitePresentation D m hm)).1,
    (GroupKernelPair.cover_fppf f p (L.ambientComponentsToResidual_flat D m hm)
      (L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness)
      (L.ambientComponentsToResidual_finitePresentation D m hm)).2.1,
    (GroupKernelPair.cover_fppf f p (L.ambientComponentsToResidual_flat D m hm)
      (L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness)
      (L.ambientComponentsToResidual_finitePresentation D m hm)).2.2,
    GroupKernelPair.cover_triangle f p⟩


include Smoothness ReductiveGroups in
/-- The middle component sequence is exact as GROUPS on every
scheme test, with the subgroup kernel and inclusion values. -/
def componentSequencePointsKernelMulEquivOfSmoothnessAndCentre
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) ≃*
      (GroupSchemeKernel.pointHom (L.ambientComponentsToResidual D m hm) X).ker := by
  letI : IsMonHom (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom :=
    (L.componentKernelIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1
  exact (ScalarFiber.postIsoPoints (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) X).trans
    (GroupSchemeKernel.pointsMulEquiv (L.ambientComponentsToResidual D m hm) X)


include Smoothness ReductiveGroups in
theorem componentSequencePointsKernelMulEquiv_val_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelComponentInvariantScheme D m hm) :
    (L.componentSequencePointsKernelMulEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups X p).val =
      p ≫ L.reducedKernelComponentsToAmbient D m hm := by
  change (p ≫ L.componentKernelComparison D m hm) ≫ _ = _
  rw [Category.assoc,L.componentKernelComparison_triangle]


include Smoothness ReductiveGroups in
theorem componentSequencePointsKernelMulEquiv_natural_of_smoothness_and_centre
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (s : Y ⟶ X)
    (p : X ⟶ L.reducedKernelComponentInvariantScheme D m hm) :
    (L.componentSequencePointsKernelMulEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups Y (s ≫ p)).val =
      s ≫ (L.componentSequencePointsKernelMulEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups X p).val := by
  rw [L.componentSequencePointsKernelMulEquiv_val_of_smoothness_and_centre,L.componentSequencePointsKernelMulEquiv_val_of_smoothness_and_centre,Category.assoc]

include Smoothness in
/-- The component sequence from a monic left map and surjective restricted residual map. -/
theorem componentSequence_fppf_exact_of_maps
    (hleft : Mono (L.reducedKernelComponentsToAmbient D m hm))
    (hphi : Surjective (L.identityResidualMapToIdentity D m hm).left) :
    Mono (L.reducedKernelComponentsToAmbient D m hm) ∧
      IsIso (L.componentKernelComparison D m hm) ∧
        Flat (L.ambientComponentsToResidual D m hm).left ∧
          Surjective (L.ambientComponentsToResidual D m hm).left ∧
            LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left :=
  ⟨hleft, L.componentKernelComparison_isIso_of_maps D m hm Smoothness hleft hphi,
    L.ambientComponentsToResidual_flat D m hm,
    L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness,
    L.ambientComponentsToResidual_finitePresentation D m hm⟩

include Smoothness ReductiveGroups in
/-- Kernel isomorphism, left mono and right fppf geometry present the
finite-etale group scheme exact sequence. All arrows are the same maps. -/
theorem componentSequence_fppf_exact_of_smoothness_and_centre :
    Mono (L.reducedKernelComponentsToAmbient D m hm) ∧
      IsIso (L.componentKernelComparison D m hm) ∧
        Flat (L.ambientComponentsToResidual D m hm).left ∧
          Surjective (L.ambientComponentsToResidual D m hm).left ∧
            LocallyOfFinitePresentation (L.ambientComponentsToResidual D m hm).left :=
  ⟨L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,
    L.componentKernelComparison_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups,L.ambientComponentsToResidual_flat D m hm,
    L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness,L.ambientComponentsToResidual_finitePresentation D m hm⟩


include Smoothness ReductiveGroups in
/-- The kernel comparison remains an iso after every scheme base
change. The right arrow retains its true fppf geometry. -/
theorem componentSequence_baseChange_exact_of_smoothness_and_centre {T : Scheme.{u}}
    (f : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    IsIso ((Over.pullback f).map (L.componentKernelComparison D m hm)) ∧
      Flat (((Over.pullback f).map (L.ambientComponentsToResidual D m hm)).left) ∧
        Surjective (((Over.pullback f).map (L.ambientComponentsToResidual D m hm)).left) ∧
          LocallyOfFinitePresentation (((Over.pullback f).map (L.ambientComponentsToResidual D m hm)).left) := by
  letI := L.componentKernelComparison_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact   ⟨inferInstance,
    MorphismProperty.overPullbackMap (P := @Flat) f _ (L.ambientComponentsToResidual_flat D m hm),
    MorphismProperty.overPullbackMap (P := @Surjective) f _ (L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness),
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) f _ (L.ambientComponentsToResidual_finitePresentation D m hm)⟩


end LocalDensityMass.BasedLattice
