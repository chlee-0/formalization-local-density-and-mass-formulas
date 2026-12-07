import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpen
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! The residual-vector quotient preserves the whole
normalized quadratic polynomial. The target polynomial ring represents vectors,
not the residual orthogonal group. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- Coordinates of the same quotient on the universal norm vector. -/
def reflectionResidualVectorCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    Fin (Module.finrank κ (L.Residual D i)) → MvPolynomial (Fin n) κ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let P := MvPolynomial (Fin n) κ
  letI : Algebra A P := ((algebraMap κ P).comp D.reduction).toAlgebra
  letI : SMul A P := Algebra.toSMul
  letI : Module A P := Algebra.toModule
  letI : SMul κ P := Algebra.toSMul
  letI : Module κ P := Algebra.toModule
  letI : IsScalarTower A κ P := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ((L.residualQuadraticBasis D i).baseChange P).equivFun
    (L.residueTensorProjection D (T := P) i
      (ScalarExtension.coordinateVector
        (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
        (MvPolynomial.X : Fin n → P)))

/-- The whole vector coordinate map comes directly from the quotient. -/
def reflectionResidualVectorPolynomialMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ →ₐ[κ]
      MvPolynomial (Fin n) κ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact MvPolynomial.aeval (L.reflectionResidualVectorCoordinates D i)

/-- The residual quadratic form in its vector basis. -/
def reflectionResidualNormPolynomial :
    letI := L.residualModule D i
    MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ := by
  letI := L.residualModule D i
  exact ScalarExtension.coordinatePolynomial
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)

/-- The universal polynomial equality retains every characteristic-two coefficient. -/
theorem reflectionResidualVectorPolynomialMap_norm :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.reflectionResidualVectorPolynomialMap D i
        (L.reflectionResidualNormPolynomial D i) =
      MvPolynomial.map D.reduction
        (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let P := MvPolynomial (Fin n) κ
  letI : Algebra A P := ((algebraMap κ P).comp D.reduction).toAlgebra
  letI : SMul A P := Algebra.toSMul
  letI : Module A P := Algebra.toModule
  letI : SMul κ P := Algebra.toSMul
  letI : Module κ P := Algebra.toModule
  letI : IsScalarTower A κ P := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let w :=
    ScalarExtension.coordinateVector
      (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
      (MvPolynomial.X : Fin n → P)
  let v := L.residueTensorProjection D (T := P) i w
  have hcoeff :
      (MvPolynomial.aeval (R := A) (MvPolynomial.X : Fin n → P)).toRingHom =
        MvPolynomial.map D.reduction := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval (R := A) (MvPolynomial.X : Fin n → P)
          (MvPolynomial.C a) = MvPolynomial.map D.reduction (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C]
      rfl
    · intro j
      change MvPolynomial.aeval (R := A) (MvPolynomial.X : Fin n → P)
          (MvPolynomial.X j) = MvPolynomial.map D.reduction (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
  change MvPolynomial.aeval (L.reflectionResidualVectorCoordinates D i)
      (ScalarExtension.coordinatePolynomial
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i)) = _
  rw [ScalarExtension.coordinatePolynomial_aeval]
  change ScalarExtension.quadratic (L.residualQuadratic D i)
      (ScalarExtension.coordinateVector (L.residualQuadraticBasis D i)
        (((L.residualQuadraticBasis D i).baseChange P).equivFun v)) = _
  rw [ScalarExtension.coordinateVector_coordinates]
  have hq := congrArg
    (fun q : QuadraticForm P _ => q w)
    (L.residueTensorProjection_quadratic D (T := P) i)
  change ScalarExtension.quadratic (L.residualQuadratic D i) v =
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w at hq
  calc
    ScalarExtension.quadratic (L.residualQuadratic D i) v =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := hq
    _ = MvPolynomial.aeval (R := A) (MvPolynomial.X : Fin n → P)
        (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero) :=
      (ScalarExtension.coordinatePolynomial_aeval
        (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
        (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero)
        (MvPolynomial.X : Fin n → P)).symm
    _ = _ := RingHom.congr_fun hcoeff _

end LocalDensityMass.BasedLattice
