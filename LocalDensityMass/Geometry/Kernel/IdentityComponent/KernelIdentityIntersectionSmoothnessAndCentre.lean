import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityIntersection
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientWholeKernelTrivialSmoothnessAndCentre

/-! The intersection of U with G⁰ equals U⁰,
through the whole quotient kernel and eta/q/phi triangle.
Exact the smoothness and center criteria remain explicit. No reduced-test or spectral replacement. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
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
variable
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local instance intersectionSmoothnessAndCentreQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance intersectionSmoothnessAndCentreHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance intersectionSmoothnessAndCentreqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance intersectionSmoothnessAndCentreJGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) := L.reducedKernelIdentityIntersectionGroup D m hm
local instance intersectionSmoothnessAndCentreUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance intersectionSmoothnessAndCentreU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance intersectionSmoothnessAndCentreG0Group : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance intersectionSmoothnessAndCentreHAmbientGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance intersectionSmoothnessAndCentreHInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance intersectionSmoothnessAndCentreHInclusionClosed : IsClosedImmersion (L.residualIdentityInclusion D).left := L.residualIdentityInclusion_closed D
local instance intersectionSmoothnessAndCentreHInclusionMono : Mono (L.residualIdentityInclusion D) := Over.mono_of_mono_left _
local instance intersectionSmoothnessAndCentreJInclusionMono : Mono (L.reducedKernelIdentityIntersectionInclusion D m hm) := by
  letI := L.reducedKernelIdentityIntersectionInclusion_closed D m hm
  exact Over.mono_of_mono_left _
local instance intersectionSmoothnessAndCentreU0ToG0Mono : Mono (L.reducedKernelIdentityToIdentity D m hm) := by
  letI := L.reducedKernelIdentityToIdentity_closed D m hm
  exact Over.mono_of_mono_left _
local instance intersectionSmoothnessAndCentreU0ToGHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) := L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance intersectionSmoothnessAndCentreJToGHom : IsMonHom (L.reducedKernelIdentityIntersectionToIdentity D m hm) := L.reducedKernelIdentityIntersectionToIdentity_isMonHom D m hm

/-- Both old triangles put the whole intersection in
the true H0 residual kernel. No equality with U0 is used here. -/
private theorem intersection_smoothness_and_centre_residualIdentity :
    L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
      L.identityResidualMapToIdentity D m hm = 1 := by
  apply (cancel_mono (L.residualIdentityInclusion D)).mp
  rw [MonObj.one_comp,Category.assoc,L.identityResidualMapToIdentity_triangle]
  change L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
    (L.identityKernelInclusion D m ≫ L.residualProductMap D m hm) = 1
  rw [← Category.assoc,L.reducedKernelIdentityIntersection_triangle,Category.assoc,
    L.residualReducedKernelSourceInclusion_identity,MonObj.comp_one]

theorem reducedKernelIdentityIntersection_pi_identity_of_quotientMono
    (hq : Mono (L.identityRightInvariantResidualIdentityFactor D m hm)) :
    L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
      L.identityRightInvariantProjection D m hm = 1 := by
  letI := hq
  apply (cancel_mono (L.identityRightInvariantResidualIdentityFactor D m hm)).mp
  rw [Category.assoc, L.identityRightInvariantResidualIdentityFactor_source,
    L.intersection_smoothness_and_centre_residualIdentity D m hm, MonObj.one_comp]

include Smoothness ReductiveGroups in
/-- Whole q-kernel triviality kills the entire eta-image of J. -/
theorem reducedKernelIdentityIntersection_pi_identity_of_smoothness_and_centre :
    L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
      L.identityRightInvariantProjection D m hm = 1 := by
  exact L.reducedKernelIdentityIntersection_pi_identity_of_quotientMono D m hm
    (L.quotientResidualIdentityFactor_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)


include Smoothness ReductiveGroups in
/-- The whole pi-kernel constructs the reverse map J→U0. -/
def reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre :
    L.reducedKernelIdentityIntersection D m hm ⟶ L.reducedKernelIdentityObject D m hm :=
  Classical.choose (L.identityRightInvariantKernel_unique_u0_lift D m hm _
    (L.reducedKernelIdentityIntersectionToIdentity D m hm)
    (L.reducedKernelIdentityIntersection_pi_identity_of_smoothness_and_centre D m hm Smoothness ReductiveGroups))

include Smoothness ReductiveGroups in
theorem reducedKernelIdentityIntersectionToU0_triangle_of_smoothness_and_centre :
    L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≫ L.reducedKernelIdentityToIdentity D m hm =
      L.reducedKernelIdentityIntersectionToIdentity D m hm :=
  (Classical.choose_spec (L.identityRightInvariantKernel_unique_u0_lift D m hm _ _
    (L.reducedKernelIdentityIntersection_pi_identity_of_smoothness_and_centre D m hm Smoothness ReductiveGroups))).1

include Smoothness ReductiveGroups in
/-- The reverse map retains both intersection projections. -/
theorem reducedKernelIdentityIntersectionToU0_inclusion_of_smoothness_and_centre :
    L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≫ L.reducedKernelIdentityInclusion D m hm =
      L.reducedKernelIdentityIntersectionInclusion D m hm := by
  letI := L.residualReducedKernelSourceInclusion_closed D m hm
  letI : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
  apply (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp
  rw [Category.assoc,← L.reducedKernelIdentityToIdentity_triangle D m hm,
    ← Category.assoc,L.reducedKernelIdentityIntersectionToU0_triangle_of_smoothness_and_centre,
    L.reducedKernelIdentityIntersection_triangle]

include Smoothness ReductiveGroups in
/-- The reverse map's categorical group laws follow from its ambient triangle and mono inclusion, not a supplied group hypothesis. -/
theorem reducedKernelIdentityIntersectionToU0_isMonHom_of_smoothness_and_centre :
    IsMonHom (L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) :=
  GroupSchemeKernel.factor_isMonHom (L.reducedKernelIdentityToIdentity D m hm)
    (L.reducedKernelIdentityIntersectionToIdentity D m hm) _
    (L.reducedKernelIdentityIntersectionToU0_triangle_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
/-- Positive U0→J and the reverse J→U0 are inverse scheme maps,
with the whole inclusions retained separately. -/
def reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre :
    L.reducedKernelIdentityObject D m hm ≅ L.reducedKernelIdentityIntersection D m hm where
  hom := L.reducedKernelIdentityToIntersection D m hm
  inv := L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  hom_inv_id := by
    apply (cancel_mono (L.reducedKernelIdentityToIdentity D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityIntersectionToU0_triangle_of_smoothness_and_centre,
      L.reducedKernelIdentityToIntersection_snd,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (L.reducedKernelIdentityIntersectionInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityToIntersection_fst,
      L.reducedKernelIdentityIntersectionToU0_inclusion_of_smoothness_and_centre,Category.id_comp]

include Smoothness ReductiveGroups in
/-- Both inverse isomorphism arrows are group maps. -/
theorem reducedKernelIdentityIntersectionIso_group_of_smoothness_and_centre :
    IsMonHom (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
      IsMonHom (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv :=
  ⟨L.reducedKernelIdentityToIntersection_isMonHom D m hm,
    L.reducedKernelIdentityIntersectionToU0_isMonHom_of_smoothness_and_centre D m hm Smoothness ReductiveGroups⟩

include Smoothness ReductiveGroups in
/-- Every scheme test sees equality of the U0 and J images
in same U, including nonreduced/nonaffine tests. -/
theorem reducedKernelIdentityIntersection_allScheme_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    (∃ q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityInclusion D m hm = p) ↔
    (∃ j : X ⟶ L.reducedKernelIdentityIntersection D m hm,
      j ≫ L.reducedKernelIdentityIntersectionInclusion D m hm = p) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q ≫ L.reducedKernelIdentityToIntersection D m hm,by
      rw [Category.assoc,L.reducedKernelIdentityToIntersection_fst]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j ≫ L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups,by
      rw [Category.assoc,L.reducedKernelIdentityIntersectionToU0_inclusion_of_smoothness_and_centre]⟩

local instance intersectionSmoothnessAndCentrePositiveHom : IsMonHom (L.reducedKernelIdentityToIntersection D m hm) := L.reducedKernelIdentityToIntersection_isMonHom D m hm
local instance intersectionSmoothnessAndCentreReverseHom : IsMonHom (L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) := L.reducedKernelIdentityIntersectionToU0_isMonHom_of_smoothness_and_centre D m hm Smoothness ReductiveGroups

include Smoothness ReductiveGroups in
/-- Every intersection point has a UNIQUE U0 lift with its
entire U inclusion, including nonaffine/nonreduced tests. -/
theorem reducedKernelIdentityIntersection_unique_u0_lift_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (j : X ⟶ L.reducedKernelIdentityIntersection D m hm) :
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityInclusion D m hm =
        j ≫ L.reducedKernelIdentityIntersectionInclusion D m hm := by
  refine ⟨j ≫ L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups,?_,?_⟩
  · dsimp only
    rw [Category.assoc,L.reducedKernelIdentityIntersectionToU0_inclusion_of_smoothness_and_centre]
  · intro q hq
    letI := L.reducedKernelIdentityInclusion_closed D m hm
    letI : Mono (L.reducedKernelIdentityInclusion D m hm) := Over.mono_of_mono_left _
    apply (cancel_mono (L.reducedKernelIdentityInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityIntersectionToU0_inclusion_of_smoothness_and_centre]
    exact hq

include Smoothness ReductiveGroups in
/-- The inverse group maps give an all-scheme-test MulEquiv, not just
an equality of geometric point images. -/
def reducedKernelIdentityIntersectionPointsMulEquivOfSmoothnessAndCentre
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelIdentityObject D m hm) ≃*
      (X ⟶ L.reducedKernelIdentityIntersection D m hm) where
  toFun p := p ≫ L.reducedKernelIdentityToIntersection D m hm
  invFun p := p ≫ L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  left_inv p := by
    dsimp only
    have h := (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom_inv_id
    change L.reducedKernelIdentityToIntersection D m hm ≫
      L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups = 𝟙 _ at h
    rw [Category.assoc,h,Category.comp_id]
  right_inv p := by
    dsimp only
    have h := (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv_hom_id
    change L.reducedKernelIdentityIntersectionToU0OfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≫
      L.reducedKernelIdentityToIntersection D m hm = 𝟙 _ at h
    rw [Category.assoc,h,Category.comp_id]
  map_mul' p q := MonObj.mul_comp p q _

include Smoothness ReductiveGroups in
/-- Full naturality under arbitrary test-scheme precomposition. -/
theorem reducedKernelIdentityIntersectionPoints_natural_of_smoothness_and_centre
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : Y ⟶ X)
    (p : X ⟶ L.reducedKernelIdentityObject D m hm) :
    L.reducedKernelIdentityIntersectionPointsMulEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups Y (f ≫ p) =
      f ≫ L.reducedKernelIdentityIntersectionPointsMulEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups X p := by
  change (f ≫ p) ≫ _ = f ≫ (p ≫ _)
  exact Category.assoc _ _ _

include Smoothness ReductiveGroups in
/-- The intersection is now connected, via the CONSTRUCTED
isomorphism from U0. No connectedness certificate is an input. -/
theorem reducedKernelIdentityIntersection_connected_of_smoothness_and_centre :
    ConnectedSpace (L.reducedKernelIdentityIntersection D m hm).left := by
  letI := L.reducedKernelIdentity_connected D m hm
  let e := L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

include Smoothness ReductiveGroups in
/-- Every scheme base change retains the same inverse intersection
maps. No field, reducedness or flatness hypothesis is needed on the new base. -/
def reducedKernelIdentityIntersectionBaseChangeIsoOfSmoothnessAndCentre {T : Scheme.{u}}
    (f : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    (Over.pullback f).obj (L.reducedKernelIdentityObject D m hm) ≅
      (Over.pullback f).obj (L.reducedKernelIdentityIntersection D m hm) :=
  (Over.pullback f).mapIso (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem reducedKernelIdentityIntersectionBaseChangeIso_group_of_smoothness_and_centre {T : Scheme.{u}}
    (f : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    letI : GrpObj ((Over.pullback f).obj (L.reducedKernelIdentityObject D m hm)) := Functor.grpObjObj
    letI : GrpObj ((Over.pullback f).obj (L.reducedKernelIdentityIntersection D m hm)) := Functor.grpObjObj
    IsMonHom (L.reducedKernelIdentityIntersectionBaseChangeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups f).hom ∧
      IsMonHom (L.reducedKernelIdentityIntersectionBaseChangeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups f).inv := by
  letI : IsMonHom (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := (L.reducedKernelIdentityIntersectionIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1
  letI : IsMonHom (L.reducedKernelIdentityIntersectionIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := (L.reducedKernelIdentityIntersectionIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).2
  dsimp [reducedKernelIdentityIntersectionBaseChangeIsoOfSmoothnessAndCentre]
  exact ⟨inferInstance,inferInstance⟩

end LocalDensityMass.BasedLattice
