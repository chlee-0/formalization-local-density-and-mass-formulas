import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitNorm

/-! The inverse norm coefficient of the same receiving tensor point. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  {T U : Type u} [CommRing T] [CommRing U]
  [Algebra A T] [Algebra κ T] [Algebra A U] [Algebra κ U]
  [towerT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
  [towerU : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ U]

/-- Mapping the stored norm unit keeps its entire inverse coefficient. -/
theorem reflectionReceivingUnitCoefficient (σ : T →ₐ[κ] U)
    (p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (↑((p.map (σ.restrictScalars A)).normUnit⁻¹) : U) = σ (↑(p.normUnit⁻¹) : T) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rfl

end LocalDensityMass.BasedLattice
