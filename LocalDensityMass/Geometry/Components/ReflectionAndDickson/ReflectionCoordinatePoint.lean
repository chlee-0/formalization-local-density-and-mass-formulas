import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualParameter
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorUnit

/-! Coordinate evaluations of the tensor reflection and both residual arrays. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal

/-- Vector and inverse coefficient determine both unit arrays. -/
private theorem coordinateUnitPoint_eq_of_data
    {k M T : Type u} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    [Module.Free k M] {r : ℕ} (b : Module.Basis (Fin r) k M) (Q : QuadraticForm k M)
    [CommRing T] [Algebra k T] {v w : T ⊗[k] M} {c d : T}
    {hvNorm : c * ScalarExtension.quadratic (T := T) Q v = 1}
    {hwNorm : d * ScalarExtension.quadratic (T := T) Q w = 1}
    (hv : v = w) (hc : c = d) :
    unitSymmetryPoint b Q v c hvNorm = unitSymmetryPoint b Q w d hwNorm := by
  subst w
  subst d
  rfl

end LocalDensityMass.QuadraticOrthogonal

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [CommRing K] [Algebra κ K]
  (x : Fin n → K)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "p" => L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "q" => MvPolynomial.map D.reduction p
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

private theorem coordinateParameter_algebraMap (hx : IsUnit (MvPolynomial.aeval x q))
    (f : MvPolynomial (Fin n) A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    L.reflectionUnitReceivingParameter D i
      (L.reflectionCoordinateParameter D i hi K x hx)
        (algebraMap (MvPolynomial (Fin n) A) R f) =
      MvPolynomial.aeval x (MvPolynomial.map D.reduction f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := L.reflectionCoordinateParameter_polynomial D i hi K x hx (1 : κ) f
  rw [map_one, one_mul] at h
  exact h

/-- Same universal point mapped along the entire coordinate receiving parameter. -/
def reflectionCoordinateTensorPoint (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (pUniversal).map (L.reflectionUnitReceivingParameter D i
    (L.reflectionCoordinateParameter D i hi K x hx))

/-- Its entire norm-lattice vector has exactly the prescribed coordinates. -/
theorem reflectionCoordinateTensorPoint_vector (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    (L.reflectionCoordinateTensorPoint D i hi K x hx).vector =
      ScalarExtension.coordinateVector
        (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero) x := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionCoordinateParameter D i hi K x hx)
  have hn := L.reflectionOpenRepresented_natural D.uniformizer i
    D.uniformizer_irreducible.ne_zero R τ (AlgHom.id A R)
  rw [AlgHom.comp_id] at hn
  change L.reflectionOpenRepresented D.uniformizer i
    D.uniformizer_irreducible.ne_zero K τ =
      L.reflectionCoordinateTensorPoint D i hi K x hx at hn
  rw [← hn, L.reflectionOpenRepresented_vector]
  apply congrArg (ScalarExtension.coordinateVector
    (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero))
  funext j
  have h := L.coordinateParameter_algebraMap D i hi K x hx (MvPolynomial.X j)
  rw [MvPolynomial.map_X, MvPolynomial.aeval_X] at h
  exact h

/-- The same stored inverse is the inverse of the base normalized-norm unit. -/
theorem reflectionCoordinateTensorPoint_inverseNorm (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    (↑((L.reflectionCoordinateTensorPoint D i hi K x hx).normUnit⁻¹) : K) =
      ↑(hx.unit⁻¹) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionCoordinateParameter D i hi K x hx)
  change τ (↑((pUniversal).normUnit⁻¹) : R) = ↑(hx.unit⁻¹)
  rw [L.reflectionUniversalPoint_inverseNorm]
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  rw [IsUnit.unit_spec]
  have h := congrArg τ (IsLocalization.Away.mul_invSelf p :
    algebraMap (MvPolynomial (Fin n) A) R p * IsLocalization.Away.invSelf p = 1)
  rw [map_mul, map_one] at h
  change τ (algebraMap (MvPolynomial (Fin n) A) R p) *
    τ (IsLocalization.Away.invSelf p) = 1 at h
  rw [L.coordinateParameter_algebraMap D i hi K x hx p] at h
  exact h

/-- Independently written residual symmetry at the quotient vector and inverse. -/
def reflectionCoordinateUnitPoint (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v := L.residueTensorProjection D (T := K) i
    (ScalarExtension.coordinateVector
      (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero) x)
  have hc : (↑(hx.unit⁻¹) : K) *
      ScalarExtension.quadratic (L.residualQuadratic D i) v = 1 := by
    have h := L.reflectionResidualUnitInverse D i
      (L.reflectionCoordinateTensorPoint D i hi K x hx)
    rw [L.reflectionCoordinateTensorPoint_vector D i hi K x hx,
      L.reflectionCoordinateTensorPoint_inverseNorm D i hi K x hx] at h
    exact h
  exact QuadraticOrthogonal.unitSymmetryPoint (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) v (↑(hx.unit⁻¹) : K) hc

/-- Entire universal coordinates evaluate to both arrays of that symmetry. -/
theorem reflectionCoordinateUnitPoint_eq_represented (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    let η := L.reflectionCoordinateParameter D i hi K x hx
    QuadraticOrthogonal.represented (T := K) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η.comp (L.reflectionUniversalUnitCoordinates D i)) =
        L.reflectionCoordinateUnitPoint D i hi K x hx := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let η := L.reflectionCoordinateParameter D i hi K x hx
  let τ := L.reflectionUnitReceivingParameter D i η
  have hcoords := L.reflectionUniversalUnitCoordinates_natural D i η
  have hnat := L.reflectionUnitPoint_receiving_natural D i (T := Bred) (U := K) η
    ((pUniversal).map (L.reflectionReducedParameterMap D i))
  rw [L.reflectionTensorPoint_map_comp] at hnat
  change QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) η (L.reflectionUniversalUnitPoint D i) =
      L.reflectionUnitPoint D i
        (L.reflectionCoordinateTensorPoint D i hi K x hx) at hnat
  have h := hcoords.trans hnat
  refine h.trans ?_
  unfold reflectionUnitPoint reflectionCoordinateUnitPoint
  apply QuadraticOrthogonal.coordinateUnitPoint_eq_of_data
  · exact congrArg (L.residueTensorProjection D (T := K) i)
      (L.reflectionCoordinateTensorPoint_vector D i hi K x hx)
  · exact L.reflectionCoordinateTensorPoint_inverseNorm D i hi K x hx

/-- The two-array point keeps the entire reduced-target quotient triangle. -/
theorem reflectionCoordinateUnitCoordinates_reduced
    (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    let η := L.reflectionCoordinateParameter D i hi K x hx
    (QuadraticOrthogonal.represented (T := K) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i)).symm (L.reflectionCoordinateUnitPoint D i hi K x hx) =
      (η.comp (L.reflectionUniversalReducedUnitCoordinates D i)).comp
        (L.residualReducedQuadraticQuotient D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let η := L.reflectionCoordinateParameter D i hi K x hx
  have h : (η.comp (L.reflectionUniversalReducedUnitCoordinates D i)).comp
      (L.residualReducedQuadraticQuotient D i) =
      η.comp (L.reflectionUniversalUnitCoordinates D i) := by
    rw [AlgHom.comp_assoc, L.reflectionUniversalReducedUnitCoordinates_full D i]
  let E := QuadraticOrthogonal.represented (T := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
  have hp := L.reflectionCoordinateUnitPoint_eq_represented D i hi K x hx
  have he := congrArg E.symm hp
  have hf : η.comp (L.reflectionUniversalUnitCoordinates D i) =
      E.symm (L.reflectionCoordinateUnitPoint D i hi K x hx) :=
    (E.symm_apply_apply (η.comp (L.reflectionUniversalUnitCoordinates D i))).symm.trans he
  exact hf.symm.trans h.symm

/-- The full receiving coordinates use the whole vector-open factorization. -/
theorem reflectionCoordinateUnitCoordinates_vectorOpen
    (hx : IsUnit (MvPolynomial.aeval x q)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    let η := L.reflectionCoordinateParameter D i hi K x hx
    η.comp (L.reflectionUniversalUnitCoordinates D i) =
      (((η.comp (Ideal.Quotient.mkₐ κ (nilradical B))).comp
        (L.reflectionResidualVectorRawMap D i)).comp
          (L.reflectionResidualVectorOpenUnitCoordinates D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let η := L.reflectionCoordinateParameter D i hi K x hx
  let σ := η.comp (Ideal.Quotient.mkₐ κ (nilradical B))
  let e := L.reflectionRawParameterEquiv D i hi
  have hσ : σ.comp e.toAlgHom = η := by
    apply AlgHom.ext
    intro z
    change η (Ideal.Quotient.mk (nilradical B) (e z)) = η z
    have h := AlgHom.congr_fun (L.reflectionRawParameterEquiv_symm D i hi) (e z)
    have hq : Ideal.Quotient.mk (nilradical B) (e z) = z :=
      h.symm.trans (e.symm_apply_apply z)
    exact congrArg η hq
  calc
    η.comp (L.reflectionUniversalUnitCoordinates D i) =
        σ.comp (e.toAlgHom.comp (L.reflectionUniversalUnitCoordinates D i)) :=
      (congrArg (fun ρ => ρ.comp (L.reflectionUniversalUnitCoordinates D i)) hσ).symm.trans
        (AlgHom.comp_assoc σ e.toAlgHom (L.reflectionUniversalUnitCoordinates D i))
    _ = σ.comp (L.reflectionRawUnitCoordinates D i) :=
      congrArg (fun ρ => σ.comp ρ) (L.reflectionRawUnitCoordinates_eq D i hi)
    _ = σ.comp ((L.reflectionResidualVectorRawMap D i).comp
        (L.reflectionResidualVectorOpenUnitCoordinates D i)) :=
      congrArg (fun ρ => σ.comp ρ) (L.reflectionResidualVectorOpenUnitCoordinates_raw D i).symm
    _ = _ := (AlgHom.comp_assoc σ (L.reflectionResidualVectorRawMap D i)
      (L.reflectionResidualVectorOpenUnitCoordinates D i)).symm

end LocalDensityMass.BasedLattice
