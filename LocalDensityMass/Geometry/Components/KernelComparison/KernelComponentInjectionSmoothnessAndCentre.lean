import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMapCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityIntersectionSmoothnessAndCentre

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
attribute [local instance] componentInjectionUGroup componentInjectionU0Group componentInjectionJGroup componentInjectionTargetGroup componentInjectionAmbientGroup componentInjectionAmbientAffineGroup componentInjectionAmbientFinite componentInjectionAmbientEtale componentInjectionProjectionHom componentInjectionSourceRing componentInjectionSourceAlgebra componentInjectionSourceGroup componentInjectionSourceAffineGroup componentInjectionAmbientHom componentInjectionUAffine componentInjectionUFinite componentInjectionMapHom

local instance componentInjectionQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm

private theorem reducedKernelAmbientComponentMap_kernel_iff_of_intersection_projection
    (hη : L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
      L.identityRightInvariantProjection D m hm = 1)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    p ≫ L.reducedKernelAmbientComponentMap D m hm = 1 ↔
      p ≫ L.reducedKernelComponentProjection D m hm = 1 := by
  constructor
  · intro hp
    let j : X ⟶ L.reducedKernelIdentityIntersection D m hm :=
      GroupSchemeKernel.lift (L.reducedKernelAmbientComponentMap D m hm) p hp
    have hj : j ≫ L.reducedKernelIdentityIntersectionInclusion D m hm = p :=
      GroupSchemeKernel.lift_inclusion _ _ _
    have hjη : (j ≫ L.reducedKernelIdentityIntersectionToIdentity D m hm) ≫
        L.identityRightInvariantProjection D m hm = 1 := by
      rw [Category.assoc, hη, MonObj.comp_one]
    obtain ⟨q,hq,_⟩ := L.identityRightInvariantKernel_unique_u0_lift D m hm X _ hjη
    letI := L.residualReducedKernelSourceInclusion_closed D m hm
    haveI : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
    have hqU : q ≫ L.reducedKernelIdentityInclusion D m hm = p := by
      apply (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp
      rw [Category.assoc, ← L.reducedKernelIdentityToIdentity_triangle D m hm,
        ← Category.assoc, hq, Category.assoc, L.reducedKernelIdentityIntersection_triangle,
        ← Category.assoc, hj]
    rw [← hqU,Category.assoc,L.reducedKernelIdentityInclusion_identity,MonObj.comp_one]
  · intro hp
    obtain ⟨q,rfl,_⟩ := L.reducedKernelIdentity_allScheme_factor D m hm X p hp
    rw [← L.reducedKernelIdentityToIntersection_fst D m hm,Category.assoc,
      Category.assoc,L.reducedKernelIdentityIntersection_identity,MonObj.comp_one,
      MonObj.comp_one]

include Smoothness ReductiveGroups in
/-- The subgroup equality gives the entire all-scheme kernel
criterion on U, with no reducedness/affineness hypothesis on the test. -/
theorem reducedKernelAmbientComponentMap_kernel_iff_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    p ≫ L.reducedKernelAmbientComponentMap D m hm = 1 ↔
      p ≫ L.reducedKernelComponentProjection D m hm = 1 := by
  exact L.reducedKernelAmbientComponentMap_kernel_iff_of_intersection_projection D m hm
    (L.reducedKernelIdentityIntersection_pi_identity_of_smoothness_and_centre D m hm Smoothness ReductiveGroups) X p


theorem reducedKernelComponentsToAmbient_mono_of_intersection_projection
    (hη : L.reducedKernelIdentityIntersectionToIdentity D m hm ≫
      L.identityRightInvariantProjection D m hm = 1) :
    Mono (L.reducedKernelComponentsToAmbient D m hm) := by
  letI := L.reducedKernelComponentsToAmbient_isMonHom D m hm
  apply ComponentKernelMap.mono_of_source_kernel (L.reducedKernelComponentProjection D m hm)
    (L.reducedKernelComponentsToAmbient D m hm)
    (L.reducedKernelComponentProjection_flat D m hm)
    (L.reducedKernelComponentProjection_surjective D m hm)
  intro X p hp
  rw [L.reducedKernelComponentsToAmbient_triangle D m hm] at hp
  exact (L.reducedKernelAmbientComponentMap_kernel_iff_of_intersection_projection D m hm hη X p).mp hp

include Smoothness ReductiveGroups in
/-- The pi0(U)→pi0(Gtilde) group morphism is a scheme mono.
The proof uses Flat-surjective covers, never global point lifts. -/
theorem reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre :
    Mono (L.reducedKernelComponentsToAmbient D m hm) := by
  exact L.reducedKernelComponentsToAmbient_mono_of_intersection_projection D m hm
    (L.reducedKernelIdentityIntersection_pi_identity_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem reducedKernelComponentPointsToAmbient_injective_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (L.reducedKernelComponentPointsToAmbient D m hm X) := by
  letI : Mono (L.reducedKernelComponentsToAmbient D m hm) :=
    L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  intro p q h
  exact (cancel_mono (L.reducedKernelComponentsToAmbient D m hm)).mp h

include Smoothness ReductiveGroups in
/-- Even on nonreduced/nonaffine tests the induced component kernel
is the unit. This is distinct from the possibly nonreduced q-kernel. -/
theorem reducedKernelComponentsToAmbient_kernel_eq_one_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelComponentInvariantScheme D m hm)
    (hp : p ≫ L.reducedKernelComponentsToAmbient D m hm = 1) : p = 1 := by
  letI : Mono (L.reducedKernelComponentsToAmbient D m hm) :=
    L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  apply (cancel_mono (L.reducedKernelComponentsToAmbient D m hm)).mp
  rw [MonObj.one_comp]
  exact hp

include Smoothness ReductiveGroups in
/-- Scheme mono and group laws survive every scheme base change. -/
theorem reducedKernelComponentsToAmbient_baseChange_of_smoothness_and_centre {T : Scheme.{u}}
    (f : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    letI : GrpObj ((Over.pullback f).obj (L.reducedKernelComponentInvariantScheme D m hm)) := Functor.grpObjObj
    letI : GrpObj ((Over.pullback f).obj (L.componentTargetObject D m)) := Functor.grpObjObj
    Mono ((Over.pullback f).map (L.reducedKernelComponentsToAmbient D m hm)) ∧
      IsMonHom ((Over.pullback f).map (L.reducedKernelComponentsToAmbient D m hm)) := by
  letI : Mono (L.reducedKernelComponentsToAmbient D m hm) :=
    L.reducedKernelComponentsToAmbient_mono_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact ⟨inferInstance,inferInstance⟩

end LocalDensityMass.BasedLattice
