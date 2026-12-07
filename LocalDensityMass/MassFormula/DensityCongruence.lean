import LocalDensityMass.LocalDensity.Basic.FinitePlace
import LocalDensityMass.LocalDensity.Odd.GramTransverseTubeMass

noncomputable section

open Matrix
open scoped Matrix

namespace LocalDensity

/-- The limit of the literal Gram congruence counts is invariant under
integral changes of basis, also in residue characteristic two. -/
theorem finitePlaceDensity_eq_of_basisChange
    {A K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Fintype (IsLocalRing.ResidueField A)] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {n : ℕ} (L L' : LocalDensityMass.BasedLattice A K n) (π : A) (hπ : Irreducible π)
    (U : GL (Fin n) A) (hG : U.valᵀ * L.gram * U.val = L'.gram) :
    finitePlaceDensity L' π hπ = finitePlaceDensity L π hπ := by
  have hc (k : ℕ) : congruenceCount π L'.gram k = congruenceCount π L.gram k :=
    congruenceCount_eq_of_basisChange π L.gram L'.gram U.val (U⁻¹).val
      U.mul_inv U.inv_mul hG k
  have hs : densitySequence π L'.gram (IsLocalRing.ResidueField A) =
      densitySequence π L.gram (IsLocalRing.ResidueField A) := by
    funext k
    simp only [densitySequence, unhalvedDensitySequence, hc]
  have hL' := hasLocalDensity_finitePlaceDensity L' π hπ
  unfold HasLocalDensity at hL'
  rw [hs] at hL'
  exact HasLocalDensity.unique (π := π) (B := L.gram)
    (κ := IsLocalRing.ResidueField A) hL' (hasLocalDensity_finitePlaceDensity L π hπ)

end LocalDensity
