import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineKernelResidueBasis

/-! The kernel restriction supplies all residual scalar actions.
These are derived actions, not supplied quotient or flatness certificates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineKernelCoordinates
open AffineEtaleReduction AffineKernelPairTensor
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B R : Type u) [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [GrpObj (affine (A := k) B)] [GrpObj (affine (A := k) R)]
  [IsMonHom (projection (k := k) B R)]
local instance : Algebra B k := counitAlgebra (k := k) B
local instance counitTower : IsScalarTower k B k :=
  IsScalarTower.of_algebraMap_eq' (by ext c; exact ((counit (A := k) B).commutes c).symm)

/-- The same inclusion gives the R action on its whole kernel ring. -/
def kernelAlgebra : Algebra R (KernelRing (k := k) B R) :=
  (restriction (k := k) B R).toRingHom.toAlgebra
/-- The B action on the whole kernel is through the same counit. -/
def residueAlgebra : Algebra B (KernelRing (k := k) B R) :=
  ((Algebra.ofId k (KernelRing (k := k) B R)).comp (counit (A := k) B)).toRingHom.toAlgebra
local instance : Algebra R (KernelRing (k := k) B R) := kernelAlgebra (k := k) B R
local instance : Algebra B (KernelRing (k := k) B R) := residueAlgebra (k := k) B R

/-- No cancellation on the receiving kernel: the B coordinate
restricts to its entire counit value. -/
theorem restriction_scalar (b : B) :
    restriction (k := k) B R (algebraMap B R b) =
      algebraMap k (KernelRing (k := k) B R) (counit (A := k) B b) := by
  apply (kernelTensor (k := k) B R).injective
  rw [show kernelTensor (k := k) B R (restriction (k := k) B R (algebraMap B R b)) =
    algebraMap B R b ⊗ₜ[B] (1 : k) from
      AlgHom.congr_fun (kernelTensor_restriction (k := k) B R) (algebraMap B R b)]
  rw [(kernelTensor (k := k) B R).commutes]
  calc
    algebraMap B R b ⊗ₜ[B] (1 : k) = (1 : R) ⊗ₜ[B] algebraMap B k b :=
      Algebra.TensorProduct.tmul_one_eq_one_tmul b
    _ = algebraMap k (R ⊗[B] k) (counit (A := k) B b) := by
      exact ((Algebra.TensorProduct.includeRight : k →ₐ[B] R ⊗[B] k).restrictScalars k).commutes _

/-- Both B-actions agree, so this is the scalar tower. -/
theorem residue_tower : IsScalarTower B R (KernelRing (k := k) B R) :=
  IsScalarTower.of_algebraMap_eq' (by ext b; exact (restriction_scalar (k := k) B R b).symm)
local instance : IsScalarTower B R (KernelRing (k := k) B R) := residue_tower (k := k) B R
local instance : IsScalarTower k R (KernelRing (k := k) B R) :=
  IsScalarTower.of_algebraMap_eq' (by ext c; exact ((restriction (k := k) B R).commutes c).symm)
local instance : IsScalarTower B k (KernelRing (k := k) B R) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The whole tensor comparison is linear over R. -/
def kernelTensorRelative : KernelRing (k := k) B R ≃ₐ[R] R ⊗[B] k where
  __ := (kernelTensor (k := k) B R).toRingEquiv
  commutes' r := AlgHom.congr_fun (kernelTensor_restriction (k := k) B R) r

/-- Entire coefficient/kernel double residue, with the same R scalar action. -/
def residualTensor : R ⊗[B] KernelRing (k := k) B R ≃ₗ[R]
    KernelRing (k := k) B R ⊗[k] KernelRing (k := k) B R :=
  ((TensorProduct.AlgebraTensorModule.assoc k B R R k (KernelRing (k := k) B R)) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      ((TensorProduct.lid k (KernelRing (k := k) B R)).restrictScalars B)).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (kernelTensorRelative (k := k) B R).symm.toLinearEquiv
      (LinearEquiv.refl k (KernelRing (k := k) B R))

theorem residualTensor_tmul (r : R) (c : KernelRing (k := k) B R) :
    residualTensor (k := k) B R (r ⊗ₜ[B] c) = restriction (k := k) B R r ⊗ₜ[k] c := by
  change (TensorProduct.AlgebraTensorModule.congr _ _) ((r ⊗ₜ[B] (1 : k)) ⊗ₜ[k] c) = _
  simp only [TensorProduct.AlgebraTensorModule.congr_tmul]
  congr 1
  exact (kernelTensorRelative (k := k) B R).symm.commutes r

end LocalDensityMass.AffineKernelCoordinates
