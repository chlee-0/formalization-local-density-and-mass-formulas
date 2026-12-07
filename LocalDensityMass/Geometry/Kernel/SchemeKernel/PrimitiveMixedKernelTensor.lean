import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineMixedKernelTensor
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveReducedPowerProjection

/-! The nested primitive image constructs all scalar actions/towers
needed by its mixed tensor equivalence. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (r : R) (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

theorem powerIntermediateTower (t : ℕ) :
    letI : Algebra (powerImage (k := k) R r t) R := powerAlgebra (k := k) R r t
    IsScalarTower (powerImage (k := k) R r t) (algebra (k := k) R r) R := by
  letI : Algebra (powerImage (k := k) R r t) R := powerAlgebra (k := k) R r t
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl

include hr in
/-- The whole R tensor_D B is compared over same R with R tensor_k Gamma(M),
where M is the power-image unit fibre. No finite/FF/basis certificate. -/
theorem power_mixed_tensor (t : ℕ) :
    let B := algebra (k := k) R r
    let H := powerImage (k := k) R r t
    letI := group (k := k) R r hr
    letI := FrobeniusImageUnitFibre.imageGroup B (generator (k := k) R r)
      (generator_comul (k := k) R r hr) t
    letI : IsMonHom (AffineKernelPairTensor.projection (k := k) B R) := projection_isMonHom (k := k) R r hr
    letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H B) :=
      FrobeniusImageUnitFibre.imageProjection B (generator (k := k) R r) (generator_comul (k := k) R r hr) t
    letI : Algebra H R := (B.val.comp H.val).toAlgebra
    letI : Module H B := @Algebra.toModule H B _ _ inferInstance
    letI : Module H R := @Algebra.toModule H R _ _ ((B.val.comp H.val).toAlgebra)
    letI : IsScalarTower k H R := powerTower (k := k) R r t
    letI : IsScalarTower H B R := powerIntermediateTower (k := k) R r t
    Nonempty (R ⊗[H] B ≃ₐ[R] R ⊗[k] AffineMixedKernelTensor.KernelRing (k := k) H B) := by
  let B := algebra (k := k) R r
  let H := powerImage (k := k) R r t
  letI := group (k := k) R r hr
  letI := FrobeniusImageUnitFibre.imageGroup B (generator (k := k) R r)
    (generator_comul (k := k) R r hr) t
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) B R) := projection_isMonHom (k := k) R r hr
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H B) :=
    FrobeniusImageUnitFibre.imageProjection B (generator (k := k) R r) (generator_comul (k := k) R r hr) t
  letI : Algebra H R := (B.val.comp H.val).toAlgebra
  letI : Module H B := @Algebra.toModule H B _ _ inferInstance
  letI : Module H R := @Algebra.toModule H R _ _ ((B.val.comp H.val).toAlgebra)
  letI : IsScalarTower k H R := powerTower (k := k) R r t
  letI : IsScalarTower H B R := powerIntermediateTower (k := k) R r t
  exact ⟨@AffineMixedKernelTensor.tensorEquiv k inferInstance H B R
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance ((B.val.comp H.val).toAlgebra) inferInstance
    inferInstance (powerTower (k := k) R r t) inferInstance (powerIntermediateTower (k := k) R r t)
    inferInstance inferInstance inferInstance inferInstance inferInstance⟩

end LocalDensityMass.PrimitiveImageAlgebra
