import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnit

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

/-- Isolate the literal quotient receiving context without unfolding either coordinate value. -/
theorem reflectionReducedReceivingTriangle :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    ∀ (f : L.residualReducedQuadraticRing D i →ₐ[κ] Bred)
      (g : L.residualQuadraticRing D i →ₐ[κ] Bred),
      f.comp (L.residualReducedQuadraticQuotient D i) = g →
      L.reflectionReducedCoordinatesMorphism D i f ≫
        L.residualReducedQuadraticInclusionOver D i =
        AffineEtaleReduction.affineMap (A := κ)
          (T := L.residualQuadraticRing D i) (U := Bred) g := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  intro f g h
  exact L.reflectionReducedCoordinates_fullTriangle D i (T := Bred) f g h

end LocalDensityMass.BasedLattice
