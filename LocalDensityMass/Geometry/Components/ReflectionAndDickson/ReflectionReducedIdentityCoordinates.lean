import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityCoordinates
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitTriangle
import LocalDensityMass.Foundations.FlatDescent.TensorFixedScalarDescent

noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "ParamRing" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] ParamRing
local notation "Bred" => B ⧸ nilradical B

/-- The named entire identity map at parameter index i and independent factor j. -/
def reflectionReducedIdentityCoordinates (j : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    L.residualQuadraticRing D j →ₐ[κ] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  exact L.reflectionIdentityCoordinates D j Bred

/-- Whole receiving-map equality, before expanding either identity value. -/
theorem reflectionReducedIdentityCoordinates_map
    {T : Type u} [CommRing T] [Algebra κ T] (j : ℕ)
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    η.comp (L.reflectionReducedIdentityCoordinates D i j) =
      L.reflectionIdentityCoordinates D j T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  exact L.reflectionIdentityCoordinates_map (T := Bred) (U := T) D j η

/-- The inherited field module is flat by the existing semisimple proof. -/
theorem reflectionReducedParameter_flatBinding :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    Module.Flat κ Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  exact TensorFixedScalar.semisimple_flat (R := κ) (M := Bred)

end LocalDensityMass.BasedLattice
