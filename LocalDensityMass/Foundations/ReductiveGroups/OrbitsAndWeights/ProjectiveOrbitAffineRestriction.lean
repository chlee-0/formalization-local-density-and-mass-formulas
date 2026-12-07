import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme

/-! # Affine chart restrictions of the retained projective orbit

Closedness of the full range makes the orbit inclusion a closed
immersion. Its restriction over a degree-one standard open is affine and
has a surjective map on sections.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitAffineRestriction

/-- An affine open pulls back along a preimmersion with closed range to an
affine open with a surjective restriction map on sections. -/
theorem affine_preimage_and_app_surjective_of_closed_range {X Y : Scheme} (f : X ⟶ Y)
    [IsPreimmersion f] (hclosed : IsClosed (Set.range f)) (U : Y.Opens)
    (hU : IsAffineOpen U) : IsAffineOpen (f ⁻¹ᵁ U) ∧ Function.Surjective (f.app U) := by
  have : IsClosedImmersion f := IsClosedImmersion.of_isPreimmersion f hclosed
  exact ⟨hU.preimage f, f.app_surjective U hU⟩

open TauCeti TauCeti.Comodule

universe u

/-- On the retained orbit with closed range, the inverse image of each linear
standard open is affine, with the surjection on its coordinate ring. -/
theorem affine_projectiveOrbit_linearChart_of_isClosed_range {k H M : Type u}
    [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m)
    (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)))
    (φ : Module.Dual k M) :
    let U := Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
      (SymmetricAlgebra.ι k (Module.Dual k M) φ)
    IsAffineOpen (projectiveOrbitι (H := H) m hm ⁻¹ᵁ U) ∧
      Function.Surjective ((projectiveOrbitι (H := H) m hm).app U) := by
  dsimp only
  refine affine_preimage_and_app_surjective_of_closed_range
    (projectiveOrbitι (H := H) m hm) ?_ _ ?_
  · rw [range_projectiveOrbitι m hm]
    exact hclosed
  · exact Proj.isAffineOpen_basicOpen _ _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k M) φ)
      (by decide : 0 < 1)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ProjectiveOrbitAffineRestriction
