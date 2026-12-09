import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorRaw
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionRawUnit
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCoordinateTransport
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorNormCoefficient

/-! Both unit arrays over the residual-vector norm open. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "q" => L.reflectionResidualNormPolynomial D i

/-- A unit point on the residual-vector norm open; its norm law is proved. -/
def reflectionResidualVectorOpenUnitPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (Localization.Away q) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let C := MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ
  let S := Localization.Away q
  let j : C →ₐ[κ] S := Algebra.algHom κ C S
  let v := ScalarExtension.coordinateVector (L.residualQuadraticBasis D i)
    (fun k => j (MvPolynomial.X k))
  have hq : ScalarExtension.quadratic (L.residualQuadratic D i) v = j q := by
    rw [← ScalarExtension.coordinatePolynomial_aeval]
    exact (AlgHom.congr_fun (MvPolynomial.aeval_unique j) q).symm
  exact QuadraticOrthogonal.unitSymmetryPoint (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) v (IsLocalization.Away.invSelf q)
      (by
        rw [hq]
        change IsLocalization.Away.invSelf q * algebraMap C S q = 1
        rw [mul_comm]
        exact IsLocalization.Away.mul_invSelf q)

/-- The same localized vector and stored inverse give both entire raw arrays. -/
theorem reflectionResidualVectorOpenUnitPoint_raw :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointMap (T := Localization.Away q) (U := B)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (L.reflectionResidualVectorRawMap D i)
      (L.reflectionResidualVectorOpenUnitPoint D i) =
        L.reflectionRawUnitPoint D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let C := MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ
  let S := Localization.Away q
  let δ := L.reflectionResidualVectorRawMap D i
  let v := ScalarExtension.coordinateVector (L.residualQuadraticBasis D i)
    (fun j => algebraMap C S (MvPolynomial.X j))
  let pRaw := (L.reflectionUniversalPoint D.uniformizer i
    D.uniformizer_irreducible.ne_zero).map
      (Algebra.TensorProduct.includeRight : R →ₐ[A] B)
  have hv : ScalarExtension.map δ v = L.residueTensorProjection D (T := B) i pRaw.vector := by
    change ScalarExtension.map δ (ScalarExtension.coordinateVector
      (L.residualQuadraticBasis D i) (fun j => algebraMap C S (MvPolynomial.X j))) = _
    rw [ScalarExtension.coordinateVector_natural]
    exact L.reflectionResidualVectorRawMap_vector D i
  have hc := L.reflectionResidualVectorRawMap_inverseNorm D i
  unfold reflectionResidualVectorOpenUnitPoint reflectionRawUnitPoint
    reflectionUnitPoint
  apply QuadraticOrthogonal.isometryPoint_natural
  intro z
  change ScalarExtension.map δ
    (z + (IsLocalization.Away.invSelf q *
      QuadraticMap.polar (ScalarExtension.quadratic (T := S) (L.residualQuadratic D i)) z v) • v) =
    ScalarExtension.map δ z +
      ((↑(pRaw.normUnit⁻¹) : B) * QuadraticMap.polar
        (ScalarExtension.quadratic (T := B) (L.residualQuadratic D i))
          (ScalarExtension.map δ z) (L.residueTensorProjection D i pRaw.vector)) •
        L.residueTensorProjection D i pRaw.vector
  rw [map_add, ScalarExtension.map_smul, map_mul,
    ← QuadraticOrthogonal.scalar_polar_natural (L.residualQuadratic D i), hv, hc]

/-- Full orthogonal coordinates, distinguished from the residual-vector polynomial ring. -/
def reflectionResidualVectorOpenUnitCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.residualQuadraticRing D i →ₐ[κ] Localization.Away q := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).symm (L.reflectionResidualVectorOpenUnitPoint D i)

/-- Whole coordinate-ring equality compares all coefficients and both arrays. -/
theorem reflectionResidualVectorOpenUnitCoordinates_raw :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    (L.reflectionResidualVectorRawMap D i).comp
        (L.reflectionResidualVectorOpenUnitCoordinates D i) =
      L.reflectionRawUnitCoordinates D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact QuadraticOrthogonal.coordinates_map_of_pointMap_eq
    (T := Localization.Away q) (U := B)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (L.reflectionResidualVectorRawMap D i)
    (L.reflectionResidualVectorOpenUnitPoint D i)
    (L.reflectionRawUnitPoint D i)
    (L.reflectionResidualVectorOpenUnitPoint_raw D i)

end LocalDensityMass.BasedLattice
