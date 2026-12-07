import LocalDensityMass.Geometry.Smoothening.SmootheningUniversal

/-! The complete universal point, retaining both matrix arrays. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The universal point of the comparison, with its
two entire matrix coordinate arrays. No terminal bound is needed to define it. -/
def universalPoint (m : ℕ) :
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier :=
  NaiveOrthogonal.represented L.gram (L.geometricDilatationSourceCoordinateMap D m)

end LocalDensityMass.BasedLattice
