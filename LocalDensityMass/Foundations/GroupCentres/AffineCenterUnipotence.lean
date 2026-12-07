import LocalDensityMass.Foundations.GroupCentres.AffineCenterReduction
import LocalDensityMass.Foundations.Unipotence.SchemeLinearGeometricUnipotence
import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentUnitriangularEmbedding

/-! Universal rational scheme unipotence of the reduced connected
centre,using its closed inclusion in the given affine group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance centerUnipotenceGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance centerUnipotenceOwnGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G
local instance centerUnipotenceOwnHom : IsMonHom (connectedCenterInclusion G) :=
  connectedCenterInclusion_isMonHom G
local instance centerUnipotenceOwnClosed : IsClosedImmersion
    (connectedCenterInclusion G).left :=
  connectedCenterInclusion_closed G
local instance centerUnipotenceOwnMono : Mono (connectedCenterInclusion G) :=
  Over.mono_of_mono_left _
local instance centerUnipotenceOwnAffine : IsAffine (connectedCenterObject G).left :=
  (connectedCenter_geometry G).1
local instance centerUnipotenceOwnFinite : LocallyOfFiniteType
    (connectedCenterObject G).hom :=
  (connectedCenter_geometry G).2.1
local instance centerUnipotenceOwnReduced : IsReduced (connectedCenterObject G).left :=
  (connectedCenter_geometry G).2.2

/-- The closed group inclusion is injective on every scheme test. -/
theorem connectedCenterPointInclusion_injective
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    Function.Injective (GroupSchemeKernel.pointHom (connectedCenterInclusion G) X) := by
  intro p q h
  exact (cancel_mono (connectedCenterInclusion G)).mp h

variable (hG : SchemeLinear.IsUnipotent G)
include hG

/-- The given ambient rational unipotence supplies geometric two-group orders through the injection. -/
theorem connectedCenterGeometricPoints_isTwoGroup
    (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K] :
    IsPGroup 2 (AffineEtaleReduction.affine (A := κ) K ⟶ connectedCenterObject G) :=
  (SchemeLinear.schemePoints_isTwoGroup_of_unipotent κ G hG (AffineEtaleReduction.affine (A := κ) K)).of_injective
    (GroupSchemeKernel.pointHom (connectedCenterInclusion G) _)
    (connectedCenterPointInclusion_injective G _)

/-- Every representation of the centre has an base-field whole invariant. -/
theorem connectedCenterSchemeRepresentation_invariant
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Module.Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (connectedCenterObject G) b) :
    ∃ v : V, v ≠ 0 ∧ SchemeLinear.coaction (connectedCenterObject G) b r v =
      v ⊗ₜ[κ] (1 : SchemeLinear.coordinateRing (connectedCenterObject G)) :=
  SchemeLinear.invariant_of_geometric_two_group (K := AlgebraicClosure κ)
    (connectedCenterObject G)
    (connectedCenterGeometricPoints_isTwoGroup G hG (AlgebraicClosure κ)) b r

/-- Universal rational scheme unipotence. No received subgroup invariant. -/
theorem connectedCenter_unipotent :
    SchemeLinear.IsUnipotent (connectedCenterObject G) :=
  SchemeLinear.unipotent_of_geometric_two_group (K := AlgebraicClosure κ)
    (connectedCenterObject G)
    (connectedCenterGeometricPoints_isTwoGroup G hG (AlgebraicClosure κ))

/-- The same invariant is fixed over every receiving algebra,including zero. -/
theorem connectedCenterSchemeRepresentation_all_algebra_fixed
    {V : Type u} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {N : ℕ} (b : Module.Basis (Fin N) κ V)
    (r : SchemeLinear.Representation (connectedCenterObject G) b) :
    ∃ v : V, v ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra κ T],
      ∀ p : AffineEtaleReduction.affine (A := κ) T ⟶ connectedCenterObject G,
      ∀ a : T, SchemeLinear.operators (connectedCenterObject G) b r T p
        (a ⊗ₜ[κ] v) = a ⊗ₜ[κ] v :=
  SchemeLinear.all_algebra_fixed_of_unipotent _ b r (connectedCenter_unipotent G hG)

/-- Base-field smooth connected unipotent central group, without positivity. -/
theorem connectedCenter_smooth_connected_unipotent :
    Smooth (connectedCenterObject G).hom ∧
      ConnectedSpace (connectedCenterObject G).left ∧
      SchemeLinear.IsUnipotent (connectedCenterObject G) :=
  ⟨connectedCenter_smooth G,connectedCenter_connected G,
    connectedCenter_unipotent G hG⟩

end LocalDensityMass.AffineCenter
