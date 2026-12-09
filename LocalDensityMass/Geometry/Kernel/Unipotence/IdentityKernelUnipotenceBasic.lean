import LocalDensityMass.Foundations.Unipotence.SchemeLinearGeometricUnipotence
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth

noncomputable section
open CategoryTheory AlgebraicGeometry Module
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
local instance identityUnipotenceUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance identityUnipotenceOwnGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance identityUnipotenceOwnInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance identityUnipotenceUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance identityUnipotenceUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance identityUnipotenceOwnClosed : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm
local instance identityUnipotenceOwnMono : Mono (L.reducedKernelIdentityInclusion D m hm) := Over.mono_of_mono_left _
local instance identityUnipotenceOwnAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance identityUnipotenceOwnFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  have he : (L.reducedKernelIdentityInclusion D m hm).left ≫
      (L.residualReducedKernelObject D m hm).hom = (L.reducedKernelIdentityObject D m hm).hom :=
    (L.reducedKernelIdentityInclusion D m hm).w
  rw [← he]
  infer_instance
local instance identityUnipotenceUreduced : IsReduced (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).2.2
local instance identityUnipotenceOwnOpen : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm

/-- U⁰ reducedness comes from its open inclusion in same reduced U;
no reducedness of the full kernel or a product is assumed. -/
theorem reducedKernelIdentity_reduced :
    IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  isReduced_of_isOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left
local instance identityUnipotenceOwnReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm


/-- True U⁰ inclusion gives an injective group map on every scheme
test. No flatness/reducedness/affineness premise on the test or its Gamma. -/
theorem reducedKernelIdentityPointInclusion_injective
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (GroupSchemeKernel.pointHom (L.reducedKernelIdentityInclusion D m hm) X) := by
  intro p q h
  exact (cancel_mono (L.reducedKernelIdentityInclusion D m hm)).mp h

/-- Same U geometric orders force U⁰ geometric point groups to
be two-groups. The inclusion is retained exactly. -/
theorem reducedKernelIdentityGeometricPoints_isTwoGroup
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K] :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) K ⟶ L.reducedKernelIdentityObject D m hm) :=
  (L.reducedKernelGeometricPoints_isTwoGroup D m hm K).of_injective
    (GroupSchemeKernel.pointHom (L.reducedKernelIdentityInclusion D m hm) _)
    (L.reducedKernelIdentityPointInclusion_injective D m hm _)

/-- Every finite-dimensional rational representation of U⁰
constructs a nonzero residue field whole coaction invariant. -/
theorem reducedKernelIdentitySchemeRepresentation_invariant
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.reducedKernelIdentityObject D m hm) b) :
    ∃ v : V, v ≠ 0 ∧ SchemeLinear.coaction (L.reducedKernelIdentityObject D m hm) b r v =
      v ⊗ₜ[κ] (1 : SchemeLinear.coordinateRing (L.reducedKernelIdentityObject D m hm)) :=
  SchemeLinear.invariant_of_geometric_two_group (K := AlgebraicClosure κ)
    (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentityGeometricPoints_isTwoGroup D m hm (AlgebraicClosure κ)) b r

/-- Residue field U⁰ is universally unipotent in the rational
scheme-representation definition. No Milne-equivalence or subgroup certificate. -/
theorem reducedKernelIdentity_unipotent :
    SchemeLinear.IsUnipotent (L.reducedKernelIdentityObject D m hm) :=
  SchemeLinear.unipotent_of_geometric_two_group (K := AlgebraicClosure κ)
    (L.reducedKernelIdentityObject D m hm)
    (L.reducedKernelIdentityGeometricPoints_isTwoGroup D m hm (AlgebraicClosure κ))

/-- The constructed base-field invariant is fixed over every receiving
algebra, including zero/nonreduced algebras, with the entire old scalar action. -/
theorem reducedKernelIdentitySchemeRepresentation_all_algebra_fixed
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.reducedKernelIdentityObject D m hm) b) :
    ∃ v : V, v ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra κ T],
      ∀ p : AffineEtaleReduction.affine (A := κ) T ⟶ L.reducedKernelIdentityObject D m hm,
      ∀ a : T, SchemeLinear.operators (L.reducedKernelIdentityObject D m hm) b r T p (a ⊗ₜ[κ] v) = a ⊗ₜ[κ] v :=
  SchemeLinear.all_algebra_fixed_of_unipotent _ b r (L.reducedKernelIdentity_unipotent D m hm)

/-- Same U⁰ has both Smoothness and universal rational unipotence,
retaining all closed normal subgroup and embedding witnesses. -/
theorem reducedKernelIdentity_smooth_unipotent :
    Smooth (L.reducedKernelIdentityObject D m hm).hom ∧
      SchemeLinear.IsUnipotent (L.reducedKernelIdentityObject D m hm) :=
  ⟨L.reducedKernelIdentity_smooth D m hm,L.reducedKernelIdentity_unipotent D m hm⟩

end LocalDensityMass.BasedLattice
