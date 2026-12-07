import LocalDensityMass.LocalDensity.Dyadic.PhysicalNInitialIndex
import LocalDensityMass.Lattice.ExteriorFiltrationLength
import LocalDensityMass.Lattice.IntegralExteriorSharpCutoff
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.NormStepDimension

/-! Lattice-index level formula. Invariant measure remains separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance high] exteriorAmbientAddCommGroup

/-- Same lattice exponent at the largest Jordan scale.
The natural binomial argument is nonnegative by the dimension balance.
A5c, finite filtration lengths and the physical-index construction must be first. -/
theorem physicalLatticeExponent_level_formula :
    L.physicalLatticeExponent D =
      (n:ℤ)*(D.ramificationIndex:ℤ)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ))-
      ((n-1:ℕ):ℤ)*((L.normCongruenceIndex D 0).toNat:ℤ)+
      ∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        (((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0)+
          (L.normCongruenceIndex D i).toNat-
          (L.normCongruenceIndex D (i+1)).toNat).choose 2:ℤ) := by
  classical
  let t := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let b : ℕ → ℕ := fun i =>
    letI := L.normStepModule D i
    (Module.finrank κ (L.NormStepQuotient D i)).choose 2
  have hwhole : L.integralExteriorLattice D=L.exteriorFiltration D t :=
    L.integralExteriorLattice_eq_filtration_of_jordanScaleBound_le D t le_rfl
  have hlen : Module.length A ((L.integralExteriorLattice D) ⧸
      (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)=
      ((∑ i∈Finset.range t,b i:ℕ):ℕ∞) := by
    rw [hwhole,L.exteriorFiltration_initial_quotient_length D t]
    simp only [Nat.cast_sum,b]
  have hq : ((Module.length A ((L.integralExteriorLattice D) ⧸
      (L.exteriorFiltration D 0).comap (L.integralExteriorLattice D).subtype)).toNat:ℤ)=
      ∑ i∈Finset.range t,(b i:ℤ) := by
    rw [hlen,ENat.toNat_natCast]
    simp only [Nat.cast_sum]
  rw [L.physicalLatticeExponent_initial_index D,hq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  letI := L.normStepModule D i
  dsimp only [b]
  rw [L.normStep_dimension_eq D i]
end LocalDensityMass.BasedLattice
