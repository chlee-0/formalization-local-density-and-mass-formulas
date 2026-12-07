import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawParameter
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedProductEquality

/-! The same reflection family on its raw active special fibre. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i m : ℕ)
  (hi : i ∈ L.residualIndices D)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- The raw family is the entire base change of the parameter map. -/
def reflectionRawFamilyCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  exact (AlgHom.liftEquiv A κ (L.geometricDilatationStage D m).carrier B)
    ((Algebra.TensorProduct.includeRight : R →ₐ[A] B).comp
      (L.reflectionFamilyAlgebraMap D m i))

/-- Every scalar and coefficient has its raw tensor value. -/
theorem reflectionRawFamilyCoordinates_tmul :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    ∀ (a : κ) (r : (L.geometricDilatationStage D m).carrier),
      L.reflectionRawFamilyCoordinates D i m (a ⊗ₜ[A] r) =
      algebraMap κ B a * ((1 : κ) ⊗ₜ[A] (L.reflectionFamilyAlgebraMap D m i r)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  intro a r
  change a • ((Algebra.TensorProduct.includeRight : R →ₐ[A] B).comp
    (L.reflectionFamilyAlgebraMap D m i)) r = _
  exact Algebra.smul_def a _

/-- The entire reduced family becomes the entire raw family map. -/
theorem reflectionRawFamilyCoordinates_triangle :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    (L.reflectionRawParameterEquiv D i hi).toAlgHom.comp
      (L.reflectionReducedFamilyCoordinates D m i) =
      L.reflectionRawFamilyCoordinates D i m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    change L.reflectionRawParameterEquiv D i hi
      (L.reflectionReducedFamilyCoordinates D m i (a ⊗ₜ[A] r)) = _
    rw [L.reflectionReducedFamilyCoordinates_tmul, map_mul,
      (L.reflectionRawParameterEquiv D i hi).commutes,
      L.reflectionRawFamilyCoordinates_tmul]
    have hParameter := congrArg
      (fun f : R →ₐ[A] B => f (L.reflectionFamilyAlgebraMap D m i r))
      (L.reflectionRawParameterEquiv_parameter D i hi)
    exact congrArg (fun z : B => algebraMap κ B a * z) hParameter


/-- The raw reflection family has its full source target. -/
def reflectionRawFamilyPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.componentResidueRingAlgebra D m
    AffineEtaleReduction.affine (A := κ) B ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  exact AffineEtaleReduction.affineMap (A := κ)
    (T := L.componentResidueRing D m) (U := B)
    (L.reflectionRawFamilyCoordinates D i m)

/-- The whole raw scheme map is the same reduced family after the quotient comparison. -/
theorem reflectionRawFamilyPoint_triangle :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    AffineEtaleReduction.affineMap (A := κ)
      (L.reflectionRawParameterEquiv D i hi).toAlgHom ≫
      L.reflectionReducedFamilyPoint D m i = L.reflectionRawFamilyPoint D i m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  change AffineEtaleReduction.affineMap (A := κ)
    (L.reflectionRawParameterEquiv D i hi).toAlgHom ≫
    AffineEtaleReduction.affineMap (A := κ) (L.reflectionReducedFamilyCoordinates D m i) =
    AffineEtaleReduction.affineMap (A := κ) (L.reflectionRawFamilyCoordinates D i m)
  rw [← AffineEtaleReduction.affineMap_comp, L.reflectionRawFamilyCoordinates_triangle D i m hi]

/-- The entire raw family followed by phi has the same supported product value. -/
theorem reflectionRawPhi_product :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionRawFamilyPoint D i m ≫ L.residualProductMap D m hm =
      AffineEtaleReduction.affineMap (A := κ)
        (L.reflectionRawParameterEquiv D i hi).toAlgHom ≫
        L.reflectionUniversalUnitMorphism D i ≫ L.residualSupportedFactor D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [← L.reflectionRawFamilyPoint_triangle D i m hi, Category.assoc,
    L.reflectionReducedPhi_product D i m hm]

end LocalDensityMass.BasedLattice
