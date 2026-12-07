import LocalDensityMass.Lattice.JordanRanks

/-! Total rank of the finite Jordan constituents. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The occurring-scale ranks sum to the ambient rank.
The assembly supplies every constituent and the finrank comparison. -/
theorem jordanRanks_sum : (∑ s∈L.jordanScales D,L.jordanRank D s)=n := by
  classical
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.jordanScales_eq D J.toFiniteModularAssembly]
  change (∑ s∈Finset.univ.image J.scale,L.jordanRank D s)=n
  rw [Finset.sum_image (fun x _ y _ h => J.scale_injective h)]
  simp_rw [L.jordanRank_eq_block D J]
  have h := J.decomposition.assembly.finrank_eq
  rw [Module.finrank_pi_fintype] at h
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h
end LocalDensityMass.BasedLattice
