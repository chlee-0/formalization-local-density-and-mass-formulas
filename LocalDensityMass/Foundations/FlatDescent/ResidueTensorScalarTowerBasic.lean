import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic

/-! Residue-field tensor quotients of the same canonical spaces.
The residue inclusion, scalar action and full quadratic polynomial agree. -/
noncomputable section
open TensorProduct Module IsLocalRing
universe u
namespace LocalDensityMass.ScalarResidualQuotient
variable (A k S M : Type u) [CommRing A] [CommRing k] [CommRing S]
    [Algebra A k] [Algebra A S] [Algebra k S] [IsScalarTower A k S]
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower A k M]

/-- Surjective scalar reduction supplies every balancing relation over the residue ring. -/
theorem residueCompatible (h : Function.Surjective (algebraMap A k)) :
    CompatibleSMul A k S M := by
  constructor
  intro b s x
  obtain ⟨a, rfl⟩ := h b
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  exact TensorProduct.smul_tmul a s x

end LocalDensityMass.ScalarResidualQuotient

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
    (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The quotient scalar action satisfies the reduction tower. -/
theorem residualModule_tower (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Module κ (L.Residual D i) := L.residualModule D i
    IsScalarTower A κ (L.Residual D i) := by
  exact ResidueScalars.module_isScalarTower D.reduction D.reduction_surjective
    (ResidueScalars.quotient_kernel_annihilates D.reduction D.uniformizer D.reduction_kernel
      (L.quadraticKernel D i)
      (fun x => L.piMultiple_le_quadraticKernel D i (L.pi_smul_mem D i x)))
end LocalDensityMass.BasedLattice
