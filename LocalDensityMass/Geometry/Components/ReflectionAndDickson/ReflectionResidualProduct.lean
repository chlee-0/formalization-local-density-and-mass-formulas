import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidueFamily
import LocalDensityMass.Geometry.Residual.ResidualProduct
import LocalDensityMass.Geometry.Smoothening.ResidueQuadraticSmoothLiftBasic

/-! The phi projections of the same retained reflection family.
The full quotient action is retained on arbitrary receiving algebras.
The independent residual symmetry formula and d(phi) remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m i : ℕ)
  {T : Type u} [CommRing T] [Algebra κ T]
local notation "S" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pReflection" => L.reflectionMatrixPoint D.uniformizer i
  D.uniformizer_irreducible.ne_zero
  (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero)
local instance reflectionProductParameterSmooth : Algebra.Smooth A S :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Each phi_j composite has precisely its retained reduced coordinates. -/
theorem reflectionResidualProduct_projection
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    (L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i) τ ≫ L.residualProductMap D m hm) ≫
      L.residualProductProjection D j =
        AffineEtaleReduction.affineMap
          ((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
            (L.residueReducedQuadraticCoordinates D m hm j)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  have h := congrArg (fun f =>
    L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i) τ ≫ f)
    (L.residualProductMap_projection D m hm j)
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  have hp := congrArg
    (fun g : AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m =>
      g ≫ L.residueReducedQuadraticMap D m hm j)
    (L.reflectionResidueFamilyPoint_coordinates (D := D) (m := m) (i := i) τ)
  exact hp.trans (AffineEtaleReduction.affineMap_comp
    (L.residueReducedQuadraticCoordinates D m hm j)
    (L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ)).symm

/-- The entire full quadratic coordinate map is recovered, including both inverse arrays.
No receiving reducedness hypothesis is used to pass through the quotient. -/
theorem reflectionResidualProduct_fullCoordinates
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra S T := τ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
    (((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
      (L.residueReducedQuadraticCoordinates D m hm j)).comp
        (L.residualReducedQuadraticQuotient D j)) =
      ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
        (L.residualQuadratic D j)).symm
          (L.smoothResidueQuadraticPointHom D j τ pReflection)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S T := τ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  rw [L.residueReducedQuadraticCoordinates_test_comp D m hm
    (L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ) j]
  apply (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)).injective
  rw [Equiv.apply_symm_apply]
  exact L.residueQuadraticCoordinates_smoothLift D m hm j τ pReflection

/-- The same phi-composite, followed by the full target inclusion,
is the whole directly reduced quotient action of the universal reflection. -/
theorem reflectionResidualProduct_fullProjection
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
      S →ₐ[A] T) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra S T := τ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
    ((L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i) τ ≫ L.residualProductMap D m hm) ≫
      L.residualProductProjection D j) ≫ L.residualReducedQuadraticInclusionOver D j =
        AffineEtaleReduction.affineMap ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
        (L.residualQuadratic D j)).symm
          (L.smoothResidueQuadraticPointHom D j τ pReflection)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra S T := τ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  rw [L.reflectionResidualProduct_projection (D := D) (m := m) (i := i) hm j τ]
  change AffineEtaleReduction.affineMap
    ((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp (L.residueReducedQuadraticCoordinates D m hm j)) ≫
      AffineEtaleReduction.affineMap (L.residualReducedQuadraticQuotient D j) = _
  exact (AffineEtaleReduction.affineMap_comp
    (L.residualReducedQuadraticQuotient D j)
    ((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
      (L.residueReducedQuadraticCoordinates D m hm j))).symm.trans
    (congrArg (fun f : L.residualQuadraticRing D j →ₐ[κ] T =>
      AffineEtaleReduction.affineMap f)
      (L.reflectionResidualProduct_fullCoordinates (D := D) (m := m) (i := i) hm j τ))

end LocalDensityMass.BasedLattice
