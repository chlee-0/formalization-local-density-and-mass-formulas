import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineClosedCoordinateSurjectivity
import LocalDensityMass.Geometry.Components.ComponentSchemes.ConstantComponentRecoveryCore
import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantGroupMap

/-! A closed subscheme of a constant finite scheme has scalar-valued
whole field coefficients. This uses coordinate quotients, not labels. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFunctionGroup
variable {k B R : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

theorem closed_field_coefficient {C K : Type u} [Fintype C] [DecidableEq C]
    [Field K] [Algebra k K]
    (j : AffineEtaleReduction.affine (A := k) R ⟶ AffineEtaleReduction.affine (A := k) (C → k))
    [IsClosedImmersion j.left] (p : R →ₐ[k] K) (f : R) :
    ∃ a : k, algebraMap k K a = p f := by
  obtain ⟨g,hg⟩ := closed_coordinates_surjective j f
  obtain ⟨a,ha⟩ := fieldPoint_scalar_range (p.comp (AffineEtaleReduction.coordinates (C → k) j)) g
  exact ⟨a,ha.trans (congrArg p hg)⟩
section Labels
attribute [local instance] Over.cartesianMonoidalCategory
variable {C D : Type u} [Group C] [Group D] [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
local instance closedLabelsSourceGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := schemeGroup
local instance closedLabelsTargetGroup : GrpObj (AffineEtaleReduction.affine (A := k) (D → k)) := schemeGroup

theorem labelHom_injective (f : AffineEtaleReduction.affine (A := k) (C → k) ⟶
    AffineEtaleReduction.affine (A := k) (D → k)) [IsMonHom f] [Mono f] : Function.Injective (labelHom f) := by
  intro c d h
  apply (evaluationPointEquiv (E := k) (C := C)).injective
  apply (cancel_mono f).mp
  exact (evaluationPointEquiv (E := k) (C := D)).symm.injective h
end Labels
end LocalDensityMass.FiniteFunctionGroup
