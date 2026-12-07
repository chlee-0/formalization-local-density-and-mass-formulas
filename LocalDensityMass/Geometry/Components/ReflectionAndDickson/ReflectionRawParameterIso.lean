import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawParameter
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedProductEquality
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawFamily
import LocalDensityMass.Foundations.Unipotence.AffineAdditiveTorsorScheme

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

/-- The raw affine fibre and its nilradical quotient are isomorphic over kappa. -/
def reflectionRawParameterIso :
    letI : Algebra A κ := D.reduction.toAlgebra
    AffineEtaleReduction.affine (A := κ) B ≅ AffineEtaleReduction.affine (A := κ) Bred := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact AffineAdditiveTorsorScheme.affineIso κ
    («R» := Bred) (S := B) (L.reflectionRawParameterEquiv D i hi)

/-- The entire forward scheme map is Spec of the inverse-quotient algebra map. -/
theorem reflectionRawParameterIso_hom :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.reflectionRawParameterIso D i hi).hom =
      AffineEtaleReduction.affineMap (A := κ)
        (L.reflectionRawParameterEquiv D i hi).toAlgHom := rfl

/-- The entire inverse scheme map is Spec of the canonical quotient. -/
theorem reflectionRawParameterIso_inv :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.reflectionRawParameterIso D i hi).inv =
      AffineEtaleReduction.affineMap (A := κ)
        (Ideal.Quotient.mkₐ κ (nilradical B)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change AffineEtaleReduction.affineMap (A := κ) (T := B) (U := Bred)
    (L.reflectionRawParameterEquiv D i hi).symm.toAlgHom =
      AffineEtaleReduction.affineMap (A := κ) (T := B) (U := Bred) (Ideal.Quotient.mkₐ κ (nilradical B))
  rw [L.reflectionRawParameterEquiv_symm]

/-- Same Iso supplies the entire raw-family scheme triangle. -/
theorem reflectionRawFamilyPoint_iso_triangle :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.componentResidueRingAlgebra D m
    (L.reflectionRawParameterIso D i hi).hom ≫
      L.reflectionReducedFamilyPoint D m i = L.reflectionRawFamilyPoint D i m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  rw [L.reflectionRawParameterIso_hom]
  exact L.reflectionRawFamilyPoint_triangle D i m hi

/-- Same Iso is USED in the entire raw-family/product comparison at every terminal stage. -/
theorem reflectionRawPhi_product_iso :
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
      (L.reflectionRawParameterIso D i hi).hom ≫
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
  rw [L.reflectionRawParameterIso_hom]
  exact L.reflectionRawPhi_product D i m hi hm

end LocalDensityMass.BasedLattice
