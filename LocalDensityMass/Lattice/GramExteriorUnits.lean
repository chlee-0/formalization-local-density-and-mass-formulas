import LocalDensityMass.Lattice.GramSmith
import LocalDensityMass.Foundations.LocalFields.SignedValuation
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-! Basis-unit valuation comparison. The
minor/base-change theorem is used directly. -/
noncomputable section
open scoped Matrix TensorProduct
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ} (D : DyadicBase A κ)

private theorem originalExteriorIntegralEquiv_value
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    DVR.value D.uniformizer D.uniformizer_irreducible
      (LinearMap.det (exteriorPower.map 2
        ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
          e.toLinearMap).map (algebraMap A F)).toLin'))=0 := by
  let bA := (Pi.basisFun A (Fin n)).exteriorPower 2
  let bF := (Pi.basisFun F (Fin n)).exteriorPower 2
  let C := LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n)) e.toLinearMap
  have hC : C.toLin'=e.toLinearMap := by
    simp only [C,LinearMap.toMatrix_eq_toMatrix',Matrix.toLin'_toMatrix']
  let extEquiv : (⋀[A]^2 (Fin n → A)) ≃ₗ[A] (⋀[A]^2 (Fin n → A)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map 2 e.toLinearMap)
      (exteriorPower.map 2 e.symm.toLinearMap)
      (re₁₂:=RingHomInvPair.ids) (re₂₁:=RingHomInvPair.ids)
      (by rw [← exteriorPower.map_comp];simp)
      (by rw [← exteriorPower.map_comp];simp)
  let B := LinearMap.toMatrix bA bA (exteriorPower.map 2 e.toLinearMap)
  have hunit : IsUnit B.det := by
    exact extEquiv.isUnit_det bA bA
  have hmat : B.map (algebraMap A F) =
      LinearMap.toMatrix bF bF (exteriorPower.map 2 (C.map (algebraMap A F)).toLin') := by
    simpa only [RingHom.mapMatrix_apply,hC] using
      (RingHom.map_toMatrix_exteriorPower (algebraMap A F) 2 C)
  have hdet : LinearMap.det (exteriorPower.map 2 (C.map (algebraMap A F)).toLin') =
      algebraMap A F B.det := by
    rw [← LinearMap.det_toMatrix bF,← hmat]
    simpa only [RingHom.mapMatrix_apply] using ((algebraMap A F).map_det B).symm
  change DVR.value D.uniformizer D.uniformizer_irreducible
    (LinearMap.det (exteriorPower.map 2 (C.map (algebraMap A F)).toLin'))=0
  rw [hdet]
  obtain ⟨u,hu⟩ := hunit
  rw [← hu]
  simpa using (DVR.value_unit_mul_pow (F:=F) D.uniformizer D.uniformizer_irreducible u 0)

/-- Both Smith changes of basis have exterior determinant value zero.
The same source bases and factors are from L. -/
theorem gramSmith_exterior_unit_changes (L : BasedLattice A F n) :
    ∃ (bdom bcod : Module.Basis (Fin n) A (Fin n → A)) (a : Fin n → A),
      (∀ i, L.gram.mulVecLin (bdom i)=a i • bcod i) ∧
      (∀ i,a i ≠ 0) ∧
      DVR.value D.uniformizer D.uniformizer_irreducible
        (LinearMap.det (exteriorPower.map 2
          ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
            bdom.equivFun.symm.toLinearMap).map (algebraMap A F)).toLin'))=0 ∧
      DVR.value D.uniformizer D.uniformizer_irreducible
        (LinearMap.det (exteriorPower.map 2
          ((LinearMap.toMatrix (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n))
            bcod.equivFun.symm.toLinearMap).map (algebraMap A F)).toLin'))=0 := by
  obtain ⟨bdom,bcod,a,ha,hne⟩ := L.gramSmith_bases
  exact ⟨bdom,bcod,a,ha,hne,
    originalExteriorIntegralEquiv_value D bdom.equivFun.symm,
    originalExteriorIntegralEquiv_value D bcod.equivFun.symm⟩
end LocalDensityMass.BasedLattice
