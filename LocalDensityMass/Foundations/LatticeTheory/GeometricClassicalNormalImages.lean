import LocalDensityMass.Foundations.Representations.GeometricUnitriangularFixedVectors
import LocalDensityMass.Foundations.OrthogonalGroups.EvenOrthogonalNormalFixedSpace

/-! The symplectic/even-orthogonal fixed-space criteria apply to groups
and embeddings defined only over the algebraic receiving field. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.Quadratic
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K W : Type u} [Field k] [Fintype k] [CharP k 2]
  [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [CharP K 2]
  [AddCommGroup W] [Module K W] [Module.Finite K W]
  (E : Over (NaiveOrthogonal.Base (A := K))) [GrpObj E]

include k in
/-- Normal symplectic images of GEOMETRIC unitriangular groups are
trivial. No ground-field model of E or its embedding is required. -/
theorem geometric_symplectic_normal_image_eq_one
    (hE : Unitriangular.HasClosedGroupEmbedding E)
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (ρ : (AffineEtaleReduction.affine (A := K) K ⟶ E) →* polarIsometryGroup B)
    [ρ.range.Normal] : ∀ p, ρ p = 1 := by
  classical
  by_cases hz : Subsingleton W
  · letI := hz
    intro p
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    exact Subsingleton.elim _ _
  letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hz
  obtain ⟨v,hv,hfix⟩ := GeometricUnitriangular.common_fixed (k := k) E hE
    ((polarNaturalRepresentation B).comp ρ)
  have hr := symplectic_normal_eq_bot_of_fixed B hB hN ρ.range ⟨v,hv,by
    intro g hg
    obtain ⟨p,rfl⟩ := hg
    exact hfix p⟩
  intro p
  have hp : ρ p ∈ ρ.range := ⟨p,rfl⟩
  rwa [hr,Subgroup.mem_bot] at hp

include k in
/-- Geometric unitriangular images stable under the even
symmetry actors are trivial, with rank two and zero included. -/
theorem geometric_orthogonal_even_normal_image_eq_one [IsAlgClosed K]
    (hE : Unitriangular.HasClosedGroupEmbedding E) (Q : QuadraticForm K W)
    (hN : Q.polarBilin.Nondegenerate)
    (ρ : (AffineEtaleReduction.affine (A := K) K ⟶ E) →* orthogonalGroup Q)
    (hn : ∀ g ∈ quadraticEvenSymmetrySubgroup Q, ∀ x ∈ ρ.range, g*x*g⁻¹ ∈ ρ.range) :
    ∀ p, ρ p = 1 := by
  classical
  by_cases hz : Subsingleton W
  · letI := hz
    intro p
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    exact Subsingleton.elim _ _
  letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hz
  obtain ⟨v,hv,hfix⟩ := GeometricUnitriangular.common_fixed (k := k) E hE
    ((orthogonalNaturalRepresentation Q).comp ρ)
  have hr := even_normal_eq_bot_of_fixed Q hN ρ.range hn ⟨v,hv,by
    intro g hg
    obtain ⟨p,rfl⟩ := hg
    exact hfix p⟩
  intro p
  have hp : ρ p ∈ ρ.range := ⟨p,rfl⟩
  rwa [hr,Subgroup.mem_bot] at hp
end LocalDensityMass.Quadratic
