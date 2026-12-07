import LocalDensityMass.Foundations.FlatDescent.StableTensorPhi
import Mathlib.RingTheory.TensorProduct.Basic

/-! Non-unital tensor multiplication and integral adjoint. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]
local instance : AddCommGroup (L.stableEnd D) :=
  Module.addCommMonoidToAddCommGroup A
local instance : AddCommGroup (L.stableForms D) :=
  Module.addCommMonoidToAddCommGroup A

/-- The integral adjoint base-changed on the same non-unital tensor algebra. -/
def stableTensorAdjoint : R ⊗[A] L.stableEnd D →ₗ[R]
    R ⊗[A] L.stableEnd D :=
  (L.stableAdjoint D).baseChange R

theorem stableTensorAdjoint_tmul (r : R) (X : L.stableEnd D) :
    L.stableTensorAdjoint D R (r ⊗ₜ[A] X)=
      r ⊗ₜ[A] L.stableAdjoint D X := rfl

theorem stableTensorAdjoint_involutive :
    Function.Involutive (L.stableTensorAdjoint D R) := by
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add,hX,hY]
  | tmul r X =>
      rw [L.stableTensorAdjoint_tmul D R,L.stableTensorAdjoint_tmul D R]
      congr 1
      apply Subtype.ext
      exact L.initialAdjoint_involutive X.val

/-- Multiplication is the non-unital tensor product. -/
theorem stableTensorAdjoint_mul (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorAdjoint D R (X*Y)=
      L.stableTensorAdjoint D R Y*L.stableTensorAdjoint D R X := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [zero_mul,map_zero,mul_zero]
  | add X X' hX hX' => simp only [add_mul,map_add,hX,hX',mul_add]
  | tmul r X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [mul_zero,map_zero,zero_mul]
      | add Y Y' hY hY' => simp only [mul_add,map_add,hY,hY',add_mul]
      | tmul s Y =>
          rw [Algebra.TensorProduct.tmul_mul_tmul,L.stableTensorAdjoint_tmul D R,
            L.stableTensorAdjoint_tmul D R,L.stableTensorAdjoint_tmul D R,
            Algebra.TensorProduct.tmul_mul_tmul,mul_comm r s]
          congr 1
          apply Subtype.ext
          exact L.initialAdjoint_mul X.val Y.val

/-- The full matrix map respects multiplication for every receiving ring. -/
theorem stableTensorMatrix_mul (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorMatrix D R (X*Y)=
      L.stableTensorMatrix D R X*L.stableTensorMatrix D R Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [zero_mul,map_zero]
  | add X X' hX hX' => simp only [add_mul,map_add,hX,hX']
  | tmul r X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [mul_zero,map_zero]
      | add Y Y' hY hY' => simp only [mul_add,map_add,hY,hY']
      | tmul s Y =>
          rw [Algebra.TensorProduct.tmul_mul_tmul,L.stableTensorMatrix_tmul D R,
            L.stableTensorMatrix_tmul D R,L.stableTensorMatrix_tmul D R]
          change (r*s) • (X.val.val*Y.val.val).map (algebraMap A R)=_
          have h : (X.val.val*Y.val.val).map (algebraMap A R)=
              X.val.val.map (algebraMap A R)*Y.val.val.map (algebraMap A R) := by
            simpa only [RingHom.mapMatrix_apply] using
              (algebraMap A R).mapMatrix.map_mul X.val.val Y.val.val
          rw [h,smul_mul_assoc,mul_smul_comm,smul_smul]

/-- Exact non-unital algebra hom;no identity is asserted inside Ttilde. -/
def stableTensorMatrixNonUnitalAlgHom :
    (R ⊗[A] L.stableEnd D) →ₙₐ[R] Matrix (Fin n) (Fin n) R where
  toFun := L.stableTensorMatrix D R
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := L.stableTensorMatrix_mul D R

theorem stableTensorAdjoint_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D) :
    TensorProduct.map f.toLinearMap LinearMap.id (L.stableTensorAdjoint D R X)=
      L.stableTensorAdjoint D S (TensorProduct.map f.toLinearMap LinearMap.id X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add X Y hX hY => simp only [map_add,hX,hY]
  | tmul r X =>
      simp only [L.stableTensorAdjoint_tmul D R,L.stableTensorAdjoint_tmul D S,
        TensorProduct.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply]

/-- Full Htilde polar identity,without cancelling a non-flat matrix inclusion or dividing by two. -/
theorem stableTensorPhi_polar (X Y : R ⊗[A] L.stableEnd D) :
    (L.stableTensorPhi D R).polarBilin X Y=
      L.stableTensorPsi D R (L.stableTensorAdjoint D R X*Y) := by
  let b : Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A
      (L.stableEnd D) := L.smoothStageBasis (L.stabilizationIndex D)
  let Q : QuadraticMap A (L.stableEnd D) (L.stableForms D) :=
    L.stablePhiQuadratic D
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply,zero_mul]
  | add X X' hX hX' => simp only [map_add,LinearMap.add_apply,add_mul,hX,hX']
  | tmul r X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [map_zero,mul_zero]
      | add Y Y' hY hY' => simp only [map_add,mul_add,hY,hY']
      | tmul s Y =>
          rw [L.stableTensorAdjoint_tmul D R,Algebra.TensorProduct.tmul_mul_tmul,
            L.stableTensorPsi_tmul D R]
          change ((Q.toBilin b).baseChange R).toQuadraticMap.polarBilin
            (r ⊗ₜ[A] X) (s ⊗ₜ[A] Y)=_
          rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
          simp only [LinearMap.add_apply,LinearMap.flip_apply,LinearMap.BilinMap.baseChange_tmul]
          rw [mul_comm s r,← TensorProduct.tmul_add]
          have h : (Q.toBilin b) X Y+(Q.toBilin b) Y X=Q.polarBilin X Y := by
            change ((Q.toBilin b)+(Q.toBilin b).flip) X Y=_
            rw [← LinearMap.BilinMap.polarBilin_toQuadraticMap,Q.toQuadraticMap_toBilin b]
          rw [h]
          congr 1
          exact L.stablePhiQuadratic_polar D X Y

/-- The full quadratic addition law in the receiving coordinate module. -/
theorem stableTensorPhi_add (X Y : R ⊗[A] L.stableEnd D) :
    L.stableTensorPhi D R (X+Y)=L.stableTensorPhi D R X+
      L.stableTensorPhi D R Y+
        L.stableTensorPsi D R (L.stableTensorAdjoint D R X*Y) := by
  rw [← L.stableTensorPhi_polar D R,QuadraticMap.polarBilin_apply_apply]
  change L.stableTensorPhi D R (X+Y)=L.stableTensorPhi D R X+
    L.stableTensorPhi D R Y+
      (L.stableTensorPhi D R (X+Y)-L.stableTensorPhi D R X-
        L.stableTensorPhi D R Y)
  abel
end LocalDensityMass.BasedLattice
