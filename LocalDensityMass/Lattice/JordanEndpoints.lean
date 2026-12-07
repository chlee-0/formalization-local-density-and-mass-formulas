import LocalDensityMass.Lattice.JordanRanks
import Mathlib.Data.Finset.Max

/-! Endpoint bindings for the finite N gap sum. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The largest Jordan scale is an occurring scale of the lattice. -/
theorem jordanScaleBound_mem :
    L.jordanScaleBound D.uniformizer D.uniformizer_irreducible ∈ L.jordanScales D := by
  classical
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  rw [L.jordanScales_eq D J,L.jordanScaleBound_eq_modularScaleBound]
  obtain ⟨j,hj⟩ := L.modularScaleBound_occurs D.uniformizer D.uniformizer_irreducible
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩

/-- The cutoff is exactly the maximum of the same occurring-scale set.
No caller nonemptiness,cutoff or endpoint certificate is used. -/
theorem jordanScaleBound_eq_max :
    L.jordanScaleBound D.uniformizer D.uniformizer_irreducible =
      (L.jordanScales D).max'
        ⟨L.jordanScaleBound D.uniformizer D.uniformizer_irreducible,
          L.jordanScaleBound_mem D⟩ := by
  classical
  let t := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  have hb (s : ℕ) (hs : s ∈ L.jordanScales D) : s ≤ t := by
    let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
    rw [L.jordanScales_eq D J] at hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    dsimp only [t]
    rw [L.jordanScaleBound_eq_modularScaleBound]
    exact J.decomposition.scale_le_largest J.scale j
  apply le_antisymm
  · exact Finset.le_max' _ _ (L.jordanScaleBound_mem D)
  · exact Finset.max'_le _ _ _ hb
end LocalDensityMass.BasedLattice
