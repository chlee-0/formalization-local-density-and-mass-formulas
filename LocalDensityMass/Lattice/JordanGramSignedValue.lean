import LocalDensityMass.Lattice.JordanGramValue
import LocalDensityMass.Foundations.LocalFields.SignedValuation

noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Signed value of the same Gram, with finite Jordan value supplied internally. -/
theorem gram_jordan_signed_value :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (L.gram.map (algebraMap A F)).det =
        ((∑ s∈L.jordanScales D,(L.jordanRank D s : ℤ)*(s:ℤ) : ℤ) : WithTop ℤ) := by
  have hd : (L.gram.map (algebraMap A F)).det = algebraMap A F L.gram.det := by
    simpa only [RingHom.mapMatrix_apply] using ((algebraMap A F).map_det L.gram).symm
  let k : ℕ := ∑ s∈L.jordanScales D,L.jordanRank D s*s
  have hv : IsDiscreteValuationRing.addVal A L.gram.det = (k : ℕ∞) := by
    simpa only [k,Nat.cast_sum,Nat.cast_mul] using L.gram_jordan_addVal_intrinsic D
  rw [hd,DVR.value_algebraMap,hv]
  change ((k : ℤ) : WithTop ℤ) = _
  simp only [k,Nat.cast_sum,Nat.cast_mul]
end LocalDensityMass.BasedLattice
