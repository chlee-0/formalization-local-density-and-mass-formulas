import LocalDensityMass.LocalDensity.Basic.FinitePlace
import LocalDensityMass.SourceDensityManuscriptClose

/-! The dyadic Euler factors of Theorem 8.1 on the dispatcher's original Gram. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators

namespace LocalDensity

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

local notation "κ" => IsLocalRing.ResidueField A

open Classical in
/-- Theorem 8.1 evaluated on the original lattice at the dispatcher's dyadic base. -/
def finitePlaceDyadicEulerValue (htwo : ¬ IsUnit (2 : A)) : ℝ :=
  letI := residue_charTwo htwo
  let D := dyadicBaseAt π hπ htwo
  ((2 : ℝ) ^ ((((L.oddResidualIndices D).card -
      ∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible +
        D.ramificationIndex - 1), if L.RescalingCondition D i then 1 else 0 : ℕ) : ℤ) +
      (L.evenResidualCount D : ℤ) - 1) *
    (Nat.card κ : ℝ) ^ (L.physicalLatticeExponent D) *
    (∏ i ∈ L.evenResidualIndices D,
      (1 - (L.densityResidualSplitSign D i : ℝ) *
        (Nat.card κ : ℝ) ^ (-((L.residualDimension D i / 2 : ℕ) : ℤ))) *
      (pFactor (Nat.card κ) (L.residualDimension D i / 2 - 1) : ℝ)) *
    ∏ i ∈ L.oddResidualIndices D, (pFactor (Nat.card κ) (L.residualDimension D i / 2) : ℝ))

/-- Over a complete dyadic DVR the dispatcher evaluates to Theorem 8.1 on the
same Gram, using the same half-normalized sequence. -/
theorem finitePlaceDensity_eq_dyadicEuler [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (htwo : ¬ IsUnit (2 : A)) :
    finitePlaceDensity L π hπ = finitePlaceDyadicEulerValue L π hπ htwo := by
  letI := residue_charTwo htwo
  let D := dyadicBaseAt π hπ htwo
  exact HasLocalDensity.unique (hasLocalDensity_finitePlaceDensity L π hπ)
    ((LocalDensity.Dyadic.hasLocalDensity_iff D L _).mpr
      (L.sourceDensity_hasLocalDensity_manuscriptClose D))

end LocalDensity
