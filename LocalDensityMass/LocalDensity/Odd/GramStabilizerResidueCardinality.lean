import LocalDensityMass.LocalDensity.Odd.GramStabilizerResidueFibers

/-! Total point count for the residue stabilizer in Gan–Yu §§6.1–6.2. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- A residue point is determined by its diagonal isometries and strict lower blocks. -/
def residueStabilizerEquiv (hπ : algebraMap A R π = 0) :
    {X : J.BlockCoordinates R // J.IsGramStabilizer X} ≃
      J.ResidueBlockIsometries R × J.ResidueLowerBlocks R :=
  (Equiv.sigmaFiberEquiv (J.residueDiagonalProjection hπ)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (J.residueDiagonalFiberEquiv hπ))

theorem residueStabilizerEquiv_fst (hπ : algebraMap A R π = 0)
    (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    (J.residueStabilizerEquiv hπ X).1 = J.residueDiagonalProjection hπ X := rfl

open scoped Matrix in
/-- The total count multiplies the cardinal of the free lower blocks by the
product of the counts for the normalized diagonal forms. -/
theorem card_residueStabilizer [Finite R] (hπ : algebraMap A R π = 0) :
    Nat.card {X : J.BlockCoordinates R // J.IsGramStabilizer X} =
      Nat.card R ^ (∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
        Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2)) *
      ∏ i : J.ScaleIndex, Nat.card
        {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R //
          IsUnit U ∧ Uᵀ * J.normalizedGramOver R i * U = J.normalizedGramOver R i} := by
  classical
  let D : J.ResidueBlockIsometries R := fun _ => ⟨1, isUnit_one, by simp⟩
  rw [Nat.card_congr (J.residueStabilizerEquiv hπ), Nat.card_prod,
    ← Nat.card_congr (J.residueDiagonalFiberEquiv hπ D), J.card_residueDiagonalFiber hπ D,
    Nat.mul_comm]
  congr 1
  exact Nat.card_pi

end LocalDensity.Odd.JordanBasis
