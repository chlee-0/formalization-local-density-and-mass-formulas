import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualProduct

/-! The same receiving full reflection point and phi projection.
Complete evaluation-map equality transports both arrays over arbitrary receiving
algebras. No own/other action or field lift is asserted here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pReflection" => L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
  (L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero)
local instance fieldActionParameterSmooth : Algebra.Smooth A R :=
  L.reflectionOpen_smooth D.uniformizer i D.uniformizer_irreducible.ne_zero

section Receiving
variable {K : Type u} [CommRing K] [Algebra κ K]
/-- The full quadratic point of the same reflection evaluation. -/
def reflectionFullQuadraticPoint (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D j) (L.residualQuadratic D j) K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact QuadraticOrthogonal.represented (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
    ((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
      (L.residueQuadraticCoordinates D m hm j))

/-- The phi_j composite and full inclusion retain this entire point. -/
theorem reflectionFullQuadraticPoint_projection (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    ((L.reflectionResidueFamilyPoint (D := D) (m := m) (i := i) τ ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D j) ≫
        L.residualReducedQuadraticInclusionOver D j =
      AffineEtaleReduction.affineMap ((QuadraticOrthogonal.represented
        (L.residualQuadraticBasis D j) (L.residualQuadratic D j)).symm
          (L.reflectionFullQuadraticPoint D i m hm j τ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra R K := τ.toRingHom.toAlgebra
  letI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun a => (τ.commutes a).symm)
  have h := L.reflectionResidualProduct_fullProjection (D := D) (m := m) (i := i) hm j τ
  have hp : L.reflectionFullQuadraticPoint D i m hm j τ =
      L.smoothResidueQuadraticPointHom D j τ pReflection :=
    L.residueQuadraticCoordinates_smoothLift D m hm j τ pReflection
  exact h.trans (congrArg (fun p => AffineEtaleReduction.affineMap
    ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j)).symm p)) hp.symm)

/-- A whole evaluation equality transports both full target arrays. -/
theorem reflectionFullQuadraticPoint_of_evaluation {T : Type u} [CommRing T] [Algebra κ T]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ)
    (τ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
      R →ₐ[A] K)
    (e : letI := L.componentResidueRingAlgebra D m
      L.componentResidueRing D m →ₐ[κ] T) (σ : T →ₐ[κ] K) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    σ.comp e = L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ →
    L.reflectionFullQuadraticPoint D i m hm j τ =
        QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D j) (L.residualQuadratic D j) σ
          (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
            (e.comp (L.residueQuadraticCoordinates D m hm j))) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  intro he
  have hc := congrArg (fun f : L.componentResidueRing D m →ₐ[κ] K =>
    f.comp (L.residueQuadraticCoordinates D m hm j)) he
  have hc' :
      (L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
        (L.residueQuadraticCoordinates D m hm j) =
      σ.comp (e.comp (L.residueQuadraticCoordinates D m hm j)) :=
    hc.symm.trans (AlgHom.comp_assoc σ e (L.residueQuadraticCoordinates D m hm j))
  change QuadraticOrthogonal.represented (L.residualQuadraticBasis D j) (L.residualQuadratic D j)
      ((L.reflectionResidueFamilyCoordinates (D := D) (m := m) (i := i) τ).comp
        (L.residueQuadraticCoordinates D m hm j)) = _
  exact (congrArg (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)) hc').trans
      (QuadraticOrthogonal.represented_natural (T := T) (U := K)
        (L.residualQuadraticBasis D j) (L.residualQuadratic D j) σ
        (e.comp (L.residueQuadraticCoordinates D m hm j)))

end Receiving

end LocalDensityMass.BasedLattice
