import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorPolynomial

/-! Coordinate lifts for the residual symmetry calculation. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (K : Type u) [CommRing K] [Algebra κ K]
local notation "b" => L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)

/-- Arbitrary residual vectors have norm-lattice coordinate lifts.
The required open-parameter unit follows internally from the first vector's norm. -/
theorem reflectionResidualCoordinatePair_exists
    (v w : letI := L.residualModule D i; K ⊗[κ] L.Residual D i)
    (hv : letI := L.residualModule D i
      IsUnit (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ∃ x y : Fin n → K,
    L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x) = v ∧
    L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b y) = w ∧
    IsUnit (MvPolynomial.aeval x q) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨v0,hv0⟩ := L.residueTensorProjection_surjective D (T := K) i v
  obtain ⟨w0,hw0⟩ := L.residueTensorProjection_surjective D (T := K) i w
  let x := ((b).baseChange K).equivFun v0
  let y := ((b).baseChange K).equivFun w0
  have hx0 : ScalarExtension.coordinateVector b x = v0 :=
    ((b).baseChange K).equivFun.symm_apply_apply v0
  have hy0 : ScalarExtension.coordinateVector b y = w0 :=
    ((b).baseChange K).equivFun.symm_apply_apply w0
  have hx : L.residueTensorProjection D (T := K) i
      (ScalarExtension.coordinateVector b x) = v := (congrArg _ hx0).trans hv0
  have hy : L.residueTensorProjection D (T := K) i
      (ScalarExtension.coordinateVector b y) = w := (congrArg _ hy0).trans hw0
  refine ⟨x,y,hx,hy,?_⟩
  have hq := congrArg (fun f : QuadraticForm K _ => f (ScalarExtension.coordinateVector b x))
    (L.residueTensorProjection_quadratic D (T := K) i)
  change ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)
      (L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x)) =
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
      (ScalarExtension.coordinateVector b x) at hq
  rw [hx] at hq
  have heval : (MvPolynomial.aeval (R := A) x).toRingHom =
      (MvPolynomial.aeval (R := κ) x).toRingHom.comp (MvPolynomial.map D.reduction) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval (R := A) x (MvPolynomial.C a) =
        MvPolynomial.aeval (R := κ) x (MvPolynomial.map D.reduction (MvPolynomial.C a))
      simpa only [MvPolynomial.map_C, MvPolynomial.aeval_C] using
        (show algebraMap A K a = (algebraMap κ K) (D.reduction a) from rfl)
    · intro j
      change MvPolynomial.aeval (R := A) x (MvPolynomial.X j) =
        MvPolynomial.aeval (R := κ) x (MvPolynomial.map D.reduction (MvPolynomial.X j))
      simp only [MvPolynomial.map_X, MvPolynomial.aeval_X]
  have he : L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
      (ScalarExtension.coordinateVector b x) = MvPolynomial.aeval x q := by
    have heA : L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
        (ScalarExtension.coordinateVector b x) =
        MvPolynomial.aeval (R := A) x
          (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero) :=
      (ScalarExtension.coordinatePolynomial_aeval b
        (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero) x).symm
    exact heA.trans (RingHom.congr_fun heval _)
  rw [he] at hq
  exact hq ▸ hv

end LocalDensityMass.BasedLattice
