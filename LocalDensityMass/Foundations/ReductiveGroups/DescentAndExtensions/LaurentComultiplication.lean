import LocalDensityMass.Lattice.QuotientBorelFlagDiagonalLattice
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-! # Comultiplication and counit of a Laurent torus

The Laurent group associated to the diagonal character image has the group-like
comultiplication and counit of its character lattice. These agree with the
monoid algebra bialgebra operations, including in rank zero.
See Milne, *Algebraic Groups*, 17.61. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LaurentComultiplication

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.UnitCharacterImage.latticeScalarGroup

variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) {N : ℕ}
  (χ : Fin N → (G ⟶ Unitriangular.glObject k 1))
  [GrpObj G] [∀ i, IsMonHom (χ i)] [IsAffine G.left]
  [hclosed : IsAlgClosed k] [hdomain : IsDomain (UnitCharacterImage.algebra G χ)]

include hclosed hdomain

/-- Literal Laurent coproduct is Mathlib's canonical `MonoidAlgebra` comultiplication. -/
theorem laurentDelta_eq_comulAlgHom :
    UnitCharacterImage.laurentDelta G χ =
      Bialgebra.comulAlgHom k
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) := by
  apply (MonoidAlgebra.lift k _ _).symm.injective
  ext z
  simp [UnitCharacterImage.laurentDelta, MonoidAlgebra.lift_symm_apply]

/-- Literal Laurent augmentation is Mathlib's canonical `MonoidAlgebra` counit. -/
theorem laurentEpsilon_eq_counitAlgHom :
    UnitCharacterImage.laurentEpsilon G χ =
      Bialgebra.counitAlgHom k
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) := by
  apply (MonoidAlgebra.lift k _ _).symm.injective
  ext z
  simp [UnitCharacterImage.laurentEpsilon, MonoidAlgebra.lift_symm_apply]

attribute [local instance] LocalDensityMass.UnitCharacterImage.latticeLaurentGroup

/-- The comultiplication of the Laurent torus is the monoid algebra comultiplication. -/
theorem laurent_hΔ :
    comultiplication (A := k)
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) =
      Bialgebra.comulAlgHom k
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) :=
  (UnitCharacterImage.laurent_delta G χ).trans (laurentDelta_eq_comulAlgHom G χ)

/-- The extracted counit of the transported Laurent torus is the canonical counit. -/
theorem laurent_counit :
    counit (A := k)
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) =
      Bialgebra.counitAlgHom k
        (MonoidAlgebra k (Multiplicative (Fin (UnitCharacterImage.latticeRank G χ) → ℤ))) :=
  (UnitCharacterImage.laurent_epsilon G χ).trans (laurentEpsilon_eq_counitAlgHom G χ)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.LaurentComultiplication
