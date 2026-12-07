import LocalDensityMass.Invariants.GramLeftDeterminant
import LocalDensityMass.Geometry.Smoothening.DeltaLieSmithLength

noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Length of the same whole source Mat/range(delta) cokernel. -/
theorem gramLeftQuotient_length :
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸
      LinearMap.range L.gramLeftMap)=
        n • IsDiscreteValuationRing.addVal A L.gram.det := by
  classical
  let b := Matrix.stdBasis A (Fin n) (Fin n)
  have h := VolumeMatrices.smith_length_det
    (R:=A) (M:=Matrix (Fin n) (Fin n) A) (N:=Matrix (Fin n) (Fin n) A)
    (I:=Fin n × Fin n) b b L.gramLeftMap L.gramLeftMap_injective
  calc
    Module.length A ((Matrix (Fin n) (Fin n) A) ⧸
        LinearMap.range L.gramLeftMap)=
        IsDiscreteValuationRing.addVal A (LinearMap.toMatrix b b L.gramLeftMap).det := h.1
    _=IsDiscreteValuationRing.addVal A (LinearMap.det L.gramLeftMap) := by
      rw [LinearMap.det_toMatrix]
    _=n • IsDiscreteValuationRing.addVal A L.gram.det := by
      rw [L.gramLeftMap_det,IsDiscreteValuationRing.addVal_pow]
end LocalDensityMass.BasedLattice
