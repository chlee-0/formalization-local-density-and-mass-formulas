import LocalDensityMass.Foundations.GroupCentres.AffineCenterUnipotence
import LocalDensityMass.Foundations.GroupCentres.IdentityCenterReduction
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! Universal rational scheme unipotence of the reduced connected
centre,using its closed inclusion in same U⁰. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local instance extractedCenterUnipotenceFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance centerUnipotenceGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance centerUnipotenceAffine : IsAffine
    (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance centerUnipotenceOwnGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm
local instance centerUnipotenceOwnHom : IsMonHom (L.identityConnectedCenterInclusion D m hm) :=
  L.identityConnectedCenterInclusion_isMonHom D m hm
local instance centerUnipotenceOwnClosed : IsClosedImmersion
    (L.identityConnectedCenterInclusion D m hm).left :=
  L.identityConnectedCenterInclusion_closed D m hm
local instance centerUnipotenceOwnMono : Mono (L.identityConnectedCenterInclusion D m hm) :=
  Over.mono_of_mono_left _
local instance centerUnipotenceOwnAffine : IsAffine (L.identityConnectedCenterObject D m hm).left :=
  (L.identityConnectedCenter_geometry D m hm).1
local instance centerUnipotenceOwnFinite : LocallyOfFiniteType
    (L.identityConnectedCenterObject D m hm).hom :=
  (L.identityConnectedCenter_geometry D m hm).2.1
local instance centerUnipotenceOwnReduced : IsReduced (L.identityConnectedCenterObject D m hm).left :=
  (L.identityConnectedCenter_geometry D m hm).2.2

/-- The closed group inclusion is injective on every scheme test. -/
theorem identityConnectedCenterPointInclusion_injective
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (GroupSchemeKernel.pointHom (L.identityConnectedCenterInclusion D m hm) X) :=
  AffineCenter.connectedCenterPointInclusion_injective (L.reducedKernelIdentityObject D m hm) X

/-- Same U⁰ supplies geometric two-group orders through the injection. -/
theorem identityConnectedCenterGeometricPoints_isTwoGroup
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K] :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) K ⟶ L.identityConnectedCenterObject D m hm) :=
  (L.reducedKernelIdentityGeometricPoints_isTwoGroup D m hm K).of_injective
    (GroupSchemeKernel.pointHom (L.identityConnectedCenterInclusion D m hm) _)
    (L.identityConnectedCenterPointInclusion_injective D m hm _)

/-- Every representation of the centre has an base-field whole invariant. -/
theorem identityConnectedCenterSchemeRepresentation_invariant
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Module.Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.identityConnectedCenterObject D m hm) b) :
    ∃ v : V, v ≠ 0 ∧ SchemeLinear.coaction (L.identityConnectedCenterObject D m hm) b r v =
      v ⊗ₜ[κ] (1 : SchemeLinear.coordinateRing (L.identityConnectedCenterObject D m hm)) :=
  AffineCenter.connectedCenterSchemeRepresentation_invariant (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (V := V) (N := N) b r

/-- Universal rational scheme unipotence. No received subgroup invariant. -/
theorem identityConnectedCenter_unipotent :
    SchemeLinear.IsUnipotent (L.identityConnectedCenterObject D m hm) :=
  AffineCenter.connectedCenter_unipotent (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)

/-- The same invariant is fixed over every receiving algebra,including zero. -/
theorem identityConnectedCenterSchemeRepresentation_all_algebra_fixed
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Module.Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (L.identityConnectedCenterObject D m hm) b) :
    ∃ v : V, v ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra κ T],
      ∀ p : AffineEtaleReduction.affine (A := κ) T ⟶ L.identityConnectedCenterObject D m hm,
      ∀ a : T, SchemeLinear.operators (L.identityConnectedCenterObject D m hm) b r T p
        (a ⊗ₜ[κ] v) = a ⊗ₜ[κ] v :=
  AffineCenter.connectedCenterSchemeRepresentation_all_algebra_fixed (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (V := V) (N := N) b r

/-- Base-field smooth connected unipotent central group, without positivity. -/
theorem identityConnectedCenter_smooth_connected_unipotent :
    Smooth (L.identityConnectedCenterObject D m hm).hom ∧
      ConnectedSpace (L.identityConnectedCenterObject D m hm).left ∧
      SchemeLinear.IsUnipotent (L.identityConnectedCenterObject D m hm) :=
  AffineCenter.connectedCenter_smooth_connected_unipotent (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)

end LocalDensityMass.BasedLattice
