import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitTriangle

/-! Whole representation and receiving naturality of the same
universal unit coordinates, before adding stages or field lifts. -/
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

/-- Representation recovers the entire universal unit point. -/
theorem reflectionUniversalUnitCoordinates_point :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    QuadraticOrthogonal.represented (T := Bred) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.reflectionUniversalUnitCoordinates D i) =
        L.reflectionUniversalUnitPoint D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  exact Equiv.apply_symm_apply _ _

/-- Ring-valued receiving maps retain both entire inverse arrays. -/
theorem reflectionUniversalUnitCoordinates_natural
    {T : Type u} [CommRing T] [Algebra κ T]
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η.comp (L.reflectionUniversalUnitCoordinates D i)) =
        QuadraticOrthogonal.pointMap (T := Bred) (U := T)
          (L.residualQuadraticBasis D i) (L.residualQuadratic D i) η
          (L.reflectionUniversalUnitPoint D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.represented_natural (T := Bred) (U := T)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) η
    (L.reflectionUniversalUnitCoordinates D i)).trans
      (congrArg (QuadraticOrthogonal.pointMap (T := Bred) (U := T)
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) η)
        (L.reflectionUniversalUnitCoordinates_point D i))

end LocalDensityMass.BasedLattice
