import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUnitFieldComparison

/-! The smooth reflection-family coordinates on the reduced
parameter fibre. All receiving coefficients come from the same map. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- Base change of same family, followed by the parameter nilradical quotient. -/
def reflectionReducedFamilyCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  exact (AlgHom.liftEquiv A κ (L.geometricDilatationStage D m).carrier Bred)
    ((L.reflectionReducedParameterMap D i).comp (L.reflectionFamilyAlgebraMap D m i))

/-- Every tensor coefficient has its source-family value. -/
theorem reflectionReducedFamilyCoordinates_tmul :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    ∀ (a : κ) (r : (L.geometricDilatationStage D m).carrier),
      L.reflectionReducedFamilyCoordinates D m i (a ⊗ₜ[A] r) =
        algebraMap κ Bred a *
          L.reflectionReducedParameterMap D i (L.reflectionFamilyAlgebraMap D m i r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  intro a r
  change a • ((L.reflectionReducedParameterMap D i).comp
    (L.reflectionFamilyAlgebraMap D m i)) r = _
  exact Algebra.smul_def a _

/-- The entire evaluation, including all tensor coefficients, is the receiving family. -/
theorem reflectionReducedFamilyCoordinates_receiving
    {T : Type u} [CommRing T] [Algebra κ T]
    (η : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    η.comp (L.reflectionReducedFamilyCoordinates D m i) =
      L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) (T := T)
        (L.reflectionUnitReceivingParameter D i η) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    change η (L.reflectionReducedFamilyCoordinates D m i (a ⊗ₜ[A] r)) = _
    rw [L.reflectionReducedFamilyCoordinates_tmul, map_mul, η.commutes,
      L.reflectionResidueFamilyCoordinates_tmul,
      L.reflectionUnitReceivingParameter_eq]
    rfl

/-- The universal reduced parameter fibre maps to same residue object. -/
def reflectionReducedFamilyPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    AffineEtaleReduction.affine (A := κ) Bred ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  exact AffineEtaleReduction.affineMap (A := κ)
    (T := L.componentResidueRing D m) (U := Bred)
    (L.reflectionReducedFamilyCoordinates D m i)

end LocalDensityMass.BasedLattice
