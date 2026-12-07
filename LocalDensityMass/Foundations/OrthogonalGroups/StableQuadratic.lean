import LocalDensityMass.Foundations.GroupSchemes.StableMaps
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Same stable phi with integral companion. No inverse2. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- Same adjoint restricted to stable non-unital algebra. -/
def stableAdjoint : L.stableEnd D →ₗ[A] L.stableEnd D :=
  (L.initialAdjoint.comp (L.stableEnd D).toSubmodule.subtype).codRestrict
    (L.stableEnd D).toSubmodule
    (fun X => L.smoothStage_adjoint_mem (L.stabilizationIndex D) X.property)

/-- Integral cross term retains stable adjoint and product. -/
theorem stablePhi_add (X Y : L.stableEnd D) :
    L.stablePhi D (X+Y)=L.stablePhi D X+L.stablePhi D Y+
      L.stablePsi D (L.stableAdjoint D X*Y) := by
  apply Subtype.ext
  exact L.initialPhi_add X.val Y.val

theorem stablePhi_smul (a : A) (X : L.stableEnd D) :
    L.stablePhi D (a • X)=(a*a) • L.stablePhi D X := by
  apply Subtype.ext
  exact L.initialPhi_smul a X.val

private def choStableCross : L.stableEnd D →ₗ[A]
    L.stableEnd D →ₗ[A] L.stableForms D :=
  LinearMap.mk₂ A (fun X Y => L.stablePsi D (L.stableAdjoint D X*Y))
    (fun X X' Y => by simp only [map_add,add_mul])
    (fun a X Y => by simp only [map_smul,smul_mul_assoc])
    (fun X Y Y' => by simp only [mul_add,map_add])
    (fun a X Y => by simp only [mul_smul_comm,map_smul])

/-- Phi as an integral quadratic map, with no half-polar reconstruction. -/
def stablePhiQuadratic :
    QuadraticMap A (L.stableEnd D) (L.stableForms D) where
  toFun := L.stablePhi D
  toFun_smul := L.stablePhi_smul D
  exists_companion' := ⟨choStableCross L D,L.stablePhi_add D⟩

/-- Whole polar coefficient, not a bilinear form obtained by dividing by two. -/
theorem stablePhiQuadratic_polar (X Y : L.stableEnd D) :
    (L.stablePhiQuadratic D).polarBilin X Y=
      L.stablePsi D (L.stableAdjoint D X*Y) := by
  rw [QuadraticMap.polarBilin_apply_apply]
  change L.stablePhi D (X+Y)-L.stablePhi D X-L.stablePhi D Y=_
  rw [L.stablePhi_add D]
  abel
end LocalDensityMass.BasedLattice
