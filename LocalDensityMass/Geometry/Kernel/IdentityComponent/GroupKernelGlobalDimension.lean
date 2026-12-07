import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelUnitPoint
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! The additive dimension formula for the whole group kernel.
The represented group structure and both unit projections
are retained. No smoothness, reducedness or dimension premise is received. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupSchemeKernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

variable [IsAffine G.left] [IsAffine H.left]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]

/-- Global dimension addition for the whole kernel, including nilpotents.
Affineness/finite type and its group/unit are derived from geometry. -/
theorem dimension_add (hflat : Flat f.left) :
    topologicalKrullDim G.left =
      topologicalKrullDim H.left + topologicalKrullDim (object f).left := by
  letI := groupObject f
  letI := (geometry f).1
  letI := (geometry f).2
  have h := GroupGammaUnitFibre.kernel_nativeUnitStalk_dimension_add f hflat
  rw [← unitPoint_point (k := k) f] at h
  change _ = _ + ringKrullDim ((object (k := k) f).left.presheaf.stalk
    ((GroupGammaUnitFibre.unitPoint (k := k) (object (k := k) f)).left
      (UnitFibreScheme.fieldPoint (k := k)))) at h
  rw [← GroupGammaUnitFibre.scheme_dimension_eq_unit G,
    ← GroupGammaUnitFibre.scheme_dimension_eq_unit H,
    ← GroupGammaUnitFibre.scheme_dimension_eq_unit (k := k) (object (k := k) f)] at h
  exact h

/-- All global dimensions are finite nonnegative naturals and add BEFORE
subtraction. No nonemptiness, finiteness or dimension certificate is supplied. -/
theorem nat_dimensions (hflat : Flat f.left) :
    ∃ g h t : ℕ, topologicalKrullDim G.left = (g : WithBot ENat) ∧
      topologicalKrullDim H.left = (h : WithBot ENat) ∧
      topologicalKrullDim (object f).left = (t : WithBot ENat) ∧ g = h + t := by
  letI := groupObject f
  letI := (geometry f).1
  letI := (geometry f).2
  obtain ⟨g, h, t, hg, hh, ht, hgt⟩ :=
    GroupGammaUnitFibre.kernel_nativeUnitStalk_nat_dimensions f hflat
  rw [← unitPoint_point (k := k) f] at ht
  change ringKrullDim ((object (k := k) f).left.presheaf.stalk
    ((GroupGammaUnitFibre.unitPoint (k := k) (object (k := k) f)).left
      (UnitFibreScheme.fieldPoint (k := k)))) = (t : WithBot ENat) at ht
  rw [← GroupGammaUnitFibre.scheme_dimension_eq_unit G] at hg
  rw [← GroupGammaUnitFibre.scheme_dimension_eq_unit H] at hh
  rw [← GroupGammaUnitFibre.scheme_dimension_eq_unit (k := k) (object (k := k) f)] at ht
  exact ⟨g, h, t, hg, hh, ht, hgt⟩

/-- Finite nonnegative dimensions justify the paper's subtraction and target
bound, retaining the whole kernel rather than its reduction. -/
theorem nat_dimension_sub (hflat : Flat f.left) :
    ∃ g h t : ℕ, topologicalKrullDim G.left = (g : WithBot ENat) ∧
      topologicalKrullDim H.left = (h : WithBot ENat) ∧
      topologicalKrullDim (object f).left = (t : WithBot ENat) ∧
      g = h + t ∧ h ≤ g ∧ t = g - h := by
  obtain ⟨g, h, t, hg, hh, ht, hgt⟩ := nat_dimensions f hflat
  refine ⟨g, h, t, hg, hh, ht, hgt, ?_, ?_⟩ <;> omega
end LocalDensityMass.GroupSchemeKernel
