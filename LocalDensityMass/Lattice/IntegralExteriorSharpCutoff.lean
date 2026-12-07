import LocalDensityMass.Lattice.IntegralExteriorCutoff
import LocalDensityMass.Geometry.Kernel.Unipotence.ExteriorFiltrationKernel

/-! The whole physical JL at the sharp Jordan cutoff. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same whole infinite exterior lattice equals the filtration at every
stage from the largest Jordan scale. No caller stabilization is assumed. -/
theorem integralExteriorLattice_eq_filtration_of_jordanScaleBound_le
    (i : ℕ) (hi : L.jordanScaleBound D.uniformizer D.uniformizer_irreducible ≤ i) :
    L.integralExteriorLattice D = L.exteriorFiltration D i := by
  have hbase : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤
      L.jordanScaleBound D.uniformizer D.uniformizer_irreducible + D.ramificationIndex := by
    rw [← L.jordanScaleBound_eq_modularScaleBound]
    omega
  have hstage : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤ i := by
    rwa [← L.jordanScaleBound_eq_modularScaleBound]
  exact (L.integralExteriorLattice_eq_cutoff D).trans
    ((L.exteriorFiltration_eq_of_modularScaleBound_le D hbase).trans
      (L.exteriorFiltration_eq_of_modularScaleBound_le D hstage).symm)
end LocalDensityMass.BasedLattice
