import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGeometryCore

/-! Scalar equivalence of same kappa identity kernel with geometric identity component. Every quotient/tensor coefficient is retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance kernelTensorRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelTensorRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelTensorResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelTensorResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelTensorOldFinite : Finite (L.geometricComponents D m) := L.geometricComponents_finite D m
local instance kernelTensorOldFintype : Fintype (L.geometricComponents D m) := Fintype.ofFinite _
local instance kernelTensorOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _
local instance kernelTensorOldDiscrete : DiscreteTopology (L.geometricComponents D m) := L.geometricComponents_discrete D m
local instance kernelTensorKappa : Algebra κ (L.geometricComponentRing D m) := L.geometricComponentRingKappaAlgebra D m

local instance kernelTensorKappaTower : IsScalarTower κ (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRing_kappaTower D m

local instance kernelTensorQCommRing : CommRing (L.identityKernelRing D m) := inferInstance
local instance kernelTensorQAlgebra : Algebra κ (L.identityKernelRing D m) := inferInstance
local instance kernelTensorQModule : Module κ (L.identityKernelRing D m) := Algebra.toModule
local instance kernelTensorGeoQCommRing : CommRing (L.identityGeometricKernelRing D m) := inferInstance
local instance kernelTensorGeoQAlgebra : Algebra (AlgebraicClosure κ) (L.identityGeometricKernelRing D m) := inferInstance
local instance kernelTensorGeoQModule : Module (AlgebraicClosure κ) (L.identityGeometricKernelRing D m) := Algebra.toModule

/-- Forward scalar map, from the entire geometric coordinate map. -/
def identityKernelTensorMap :
    AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m →ₐ[AlgebraicClosure κ]
      L.identityGeometricKernelRing D m :=
  Algebra.TensorProduct.lift (Algebra.ofId (AlgebraicClosure κ) _)
    (L.identityKernelGeometricMap D m) (fun _ _ => Commute.all _ _)

/-- Every field and quotient coefficient retains its exact source value. -/
theorem identityKernelTensorMap_tmul (a : AlgebraicClosure κ) (r : L.componentResidueRing D m) :
    L.identityKernelTensorMap D m (a ⊗ₜ[κ] L.identityKernelQuotient D m r) =
      (Ideal.Quotient.mkₐ (AlgebraicClosure κ)
        (Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))))
          (L.residueTensorEquiv D m (a ⊗ₜ[κ] r)) := by
  change algebraMap (AlgebraicClosure κ) _ a *
    L.identityKernelGeometricMap D m (L.identityKernelQuotient D m r) = _
  rw [identityKernelGeometricMap_coefficients]
  have he : L.residueTensorEquiv D m (a ⊗ₜ[κ] r) =
      algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) a *
        L.residueCoordinateInclusion D m r := by
    change L.residueTensorEquiv D m (a ⊗ₜ[κ] r) =
      algebraMap (AlgebraicClosure κ) (L.geometricComponentRing D m) a *
        L.residueTensorEquiv D m (1 ⊗ₜ[κ] r)
    rw [← (L.residueTensorEquiv D m).commutes a, ← map_mul]
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
  rw [he, map_mul, AlgHom.commutes]
  rfl

/-- Whole geometric maps back to the scalar-extended quotient. -/
def identityKernelTensorRawInverse : L.geometricComponentRing D m →ₐ[AlgebraicClosure κ]
    AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m :=
  (Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure κ) (AlgebraicClosure κ))
    (L.identityKernelQuotient D m)).comp (L.residueTensorEquiv D m).symm.toAlgHom

/-- The identity idempotent becomes one in same whole tensor quotient. -/
theorem identityKernelTensorRawInverse_idempotent :
    L.identityKernelTensorRawInverse D m (L.identityGeometricIdempotent D m) = 1 := by
  have he : L.residueTensorEquiv D m (1 ⊗ₜ[κ] L.identityResidueIdempotent D m) =
      L.identityGeometricIdempotent D m := L.identityResidueIdempotent_geometric D m
  have hi := congrArg (L.residueTensorEquiv D m).symm he
  rw [AlgEquiv.symm_apply_apply] at hi
  have hu : L.identityKernelQuotient D m (L.identityResidueIdempotent D m) = 1 := by
    have hz : L.identityKernelQuotient D m (1-L.identityResidueIdempotent D m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_one] at hz
    exact (sub_eq_zero.mp hz).symm
  change Algebra.TensorProduct.map _ _ ((L.residueTensorEquiv D m).symm _) = 1
  rw [← hi, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hu]
  rfl

/-- Inverse on the entire geometric identity quotient. -/
def identityKernelTensorInverse : L.identityGeometricKernelRing D m →ₐ[AlgebraicClosure κ]
    AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m := by
  apply Ideal.Quotient.liftₐ _ (L.identityKernelTensorRawInverse D m)
  change Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m)) ≤
    RingHom.ker (L.identityKernelTensorRawInverse D m).toRingHom
  rw [Ideal.span_le]
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  change L.identityKernelTensorRawInverse D m (1-L.identityGeometricIdempotent D m) = 0
  rw [map_sub, map_one, identityKernelTensorRawInverse_idempotent, sub_self]

/-- Every pure tensor is retained by the inverse quotient map. -/
theorem identityKernelTensorInverse_tmul (a : AlgebraicClosure κ) (r : L.componentResidueRing D m) :
    L.identityKernelTensorInverse D m
      ((Ideal.Quotient.mkₐ (AlgebraicClosure κ)
        (Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))))
          (L.residueTensorEquiv D m (a ⊗ₜ[κ] r))) =
      a ⊗ₜ[κ] L.identityKernelQuotient D m r := by
  change Algebra.TensorProduct.map _ _ ((L.residueTensorEquiv D m).symm
    (L.residueTensorEquiv D m (a ⊗ₜ[κ] r))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Whole scalar extension of same κ-kernel equals its geometric identity quotient. -/
def identityKernelTensorEquiv : AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m ≃ₐ[AlgebraicClosure κ]
    L.identityGeometricKernelRing D m where
  __ := L.identityKernelTensorMap D m
  invFun := L.identityKernelTensorInverse D m
  left_inv z := by
    change L.identityKernelTensorInverse D m (L.identityKernelTensorMap D m z) = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      change L.identityKernelTensorInverse D m (L.identityKernelTensorMap D m
        (a ⊗ₜ[κ] L.identityKernelQuotient D m r)) = a ⊗ₜ[κ] L.identityKernelQuotient D m r
      rw [identityKernelTensorMap_tmul, identityKernelTensorInverse_tmul]
  right_inv z := by
    change L.identityKernelTensorMap D m (L.identityKernelTensorInverse D m z) = z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w,rfl⟩ := (L.residueTensorEquiv D m).surjective r
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a r =>
      change L.identityKernelTensorMap D m (L.identityKernelTensorInverse D m
        ((Ideal.Quotient.mkₐ (AlgebraicClosure κ) (Ideal.span ({1-L.identityGeometricIdempotent D m} :
          Set (L.geometricComponentRing D m)))) (L.residueTensorEquiv D m (a ⊗ₜ[κ] r)))) = _
      rw [identityKernelTensorInverse_tmul, identityKernelTensorMap_tmul]
      rfl

/-- Every quotient and field coefficient of the same scalar equivalence. -/
theorem identityKernelTensorEquiv_tmul (a : AlgebraicClosure κ) (r : L.componentResidueRing D m) :
    L.identityKernelTensorEquiv D m (a ⊗ₜ[κ] L.identityKernelQuotient D m r) =
      (Ideal.Quotient.mkₐ (AlgebraicClosure κ)
        (Ideal.span ({1-L.identityGeometricIdempotent D m} : Set (L.geometricComponentRing D m))))
          (L.residueTensorEquiv D m (a ⊗ₜ[κ] r)) :=
  L.identityKernelTensorMap_tmul D m a r

/-- Old-closure base change of κ-kernel is connected. -/
theorem identityKernel_geometricallyConnected :
    ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m)) := by
  letI := L.identityGeometricKernel_connected D m
  let H : PrimeSpectrum (L.identityGeometricKernelRing D m) ≃ₜ
      PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.identityKernelRing D m) :=
    PrimeSpectrum.homeomorphOfRingEquiv (L.identityKernelTensorEquiv D m).symm.toRingEquiv
  exact H.surjective.connectedSpace H.continuous
end LocalDensityMass.BasedLattice
