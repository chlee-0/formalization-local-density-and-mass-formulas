import LocalDensityMass.Foundations.Unipotence.SolvableCommutatorProper
import LocalDensityMass.Geometry.Kernel.IdentityComponent.GroupKernelGlobalDimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Strict finite-dimensional descent on the same whole commutator quotient.
The nonzero ideal gives a full dimension-plus-one inequality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj nonZeroDivisors
universe u
namespace LocalDensityMass.CommutatorWords
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom] [Smooth G.hom] [ConnectedSpace G.left]
local instance dimensionClosureGroup : GrpObj (closureObject G) := closureGroup G
local notation "P" => 𝟙_ (Over (NaiveOrthogonal.Base (A := k)))

/-- A nonzero element of the whole old ideal is a nonzero divisor in
the ambient domain. No radical,dimension or regular-element certificate. -/
theorem closure_coordinate_dimension_succ_le [Group.IsSolvable (P ⟶ G)]
    (h : ¬ IsCommMonObj G) :
    ringKrullDim (closureAlgebra G) + 1 ≤ ringKrullDim (NaiveOrthogonal.globalRing G) := by
  letI := ambient_integral G
  obtain ⟨r,hr,hr0⟩ := (Submodule.ne_bot_iff _).mp (intersection_ne_bot G h)
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (intersection G))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hr0)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hr)

/-- Finite natural dimensions are obtained BEFORE strict comparison. -/
theorem closure_nat_dimension_drop [Group.IsSolvable (P ⟶ G)]
    (h : ¬ IsCommMonObj G) : ∃ g c : ℕ,
      topologicalKrullDim G.left = (g : WithBot ENat) ∧
      topologicalKrullDim (closureObject G).left = (c : WithBot ENat) ∧ c < g := by
  letI := (closure_geometry G).1
  letI := (closure_geometry G).2.1
  obtain ⟨g,_,_,hg,_,_,_⟩ := GroupSchemeKernel.nat_dimensions (𝟙 G) (by infer_instance)
  obtain ⟨c,_,_,hc,_,_,_⟩ := GroupSchemeKernel.nat_dimensions (𝟙 (closureObject G)) (by infer_instance)
  have hG : topologicalKrullDim G.left = ringKrullDim (NaiveOrthogonal.globalRing G) :=
    ((ComponentAffine.globalIso G).hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have hC : topologicalKrullDim (closureObject G).left = ringKrullDim (closureAlgebra G) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  have hs := closure_coordinate_dimension_succ_le G h
  rw [← hG,← hC,hg,hc] at hs
  have hn : c + 1 ≤ g := by exact_mod_cast hs
  exact ⟨g,c,hg,hc,by omega⟩

/-- The strict inequality needed by the Lie–Kolchin induction. -/
theorem closure_dimension_lt [Group.IsSolvable (P ⟶ G)]
    (h : ¬ IsCommMonObj G) :
    topologicalKrullDim (closureObject G).left < topologicalKrullDim G.left := by
  obtain ⟨g,c,hg,hc,hlt⟩ := closure_nat_dimension_drop G h
  rw [hg,hc]
  exact_mod_cast hlt
end LocalDensityMass.CommutatorWords
