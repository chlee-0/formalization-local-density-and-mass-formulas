import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnit
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitReceiving

noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Reduced-to-full inclusion retains the whole universal map. -/
theorem reflectionUniversalUnitMorphism_full :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    L.reflectionUniversalUnitMorphism D i ≫ L.residualReducedQuadraticInclusionOver D i =
      AffineEtaleReduction.affineMap (A := κ)
        (T := L.residualQuadraticRing D i) (U := Bred)
        (L.reflectionUniversalUnitCoordinates D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  unfold reflectionUniversalUnitMorphism
  exact L.reflectionReducedReceivingTriangle D i
    (L.reflectionUniversalReducedUnitCoordinates D i)
    (L.reflectionUniversalUnitCoordinates D i)
    (L.reflectionUniversalReducedUnitCoordinates_full D i)

end LocalDensityMass.BasedLattice
