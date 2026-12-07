import LocalDensityMass.Foundations.FlatDescent.StableTensor
import LocalDensityMass.Foundations.OrthogonalGroups.StableQuadratic
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-! Direct integral ordered-basis comparison. No inverse two. -/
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

/-- Same integral quadratic map, extended through ordered A-basis. -/
def stableTensorPhi : QuadraticMap R (R ⊗[A] L.stableEnd D)
    (R ⊗[A] L.stableForms D) :=
  LinearMap.BilinMap.toQuadraticMap ((QuadraticMap.toBilin (L.stablePhiQuadratic D)
    (L.smoothStageBasis (L.stabilizationIndex D))).baseChange R)

/-- Pure tensors recover the phi with its exact quadratic coefficient. -/
theorem stableTensorPhi_tmul (r : R) (X : L.stableEnd D) :
    L.stableTensorPhi D R (r ⊗ₜ[A] X)=
      (r*r) ⊗ₜ[A] L.stablePhi D X := by
  rw [stableTensorPhi,LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.baseChange_tmul]
  have h : (QuadraticMap.toBilin (L.stablePhiQuadratic D)
    (L.smoothStageBasis (L.stabilizationIndex D))) X X=L.stablePhiQuadratic D X :=
    congrArg (fun q : QuadraticMap A (L.stableEnd D) (L.stableForms D) => q X)
      (QuadraticMap.toQuadraticMap_toBilin (L.stablePhiQuadratic D)
        (L.smoothStageBasis (L.stabilizationIndex D)))
  rw [h]
  rfl

private theorem choTensorPhiBilinear_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X Y : R ⊗[A] L.stableEnd D) :
    TensorProduct.map f.toLinearMap LinearMap.id ((QuadraticMap.toBilin (L.stablePhiQuadratic D)
    (L.smoothStageBasis (L.stabilizationIndex D))).baseChange R X Y)=
      (QuadraticMap.toBilin (L.stablePhiQuadratic D)
    (L.smoothStageBasis (L.stabilizationIndex D))).baseChange S (TensorProduct.map f.toLinearMap LinearMap.id X)
        (TensorProduct.map f.toLinearMap LinearMap.id Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,LinearMap.zero_apply]
  | add X X' hX hX' => simp only [map_add,LinearMap.add_apply,hX,hX']
  | tmul r X =>
      induction Y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add Y Y' hY hY' => simp only [map_add,hY,hY']
      | tmul s Y =>
          simp only [TensorProduct.map_tmul,LinearMap.id_apply,AlgHom.toLinearMap_apply,
            LinearMap.BilinMap.baseChange_tmul,map_mul]

/-- Entire receiving-ring naturality; no flatness or receiver lift is required. -/
theorem stableTensorPhi_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D) :
    TensorProduct.map f.toLinearMap LinearMap.id (L.stableTensorPhi D R X)=
      L.stableTensorPhi D S (TensorProduct.map f.toLinearMap LinearMap.id X) :=
  choTensorPhiBilinear_natural L D R f X X

private def choTensorGramBilinear : (R ⊗[A] L.stableEnd D) →ₗ[R]
    (R ⊗[A] L.stableEnd D) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  LinearMap.mk₂ R
    (fun X Y => (L.stableTensorMatrix D R X).transpose*
      L.gram.map (algebraMap A R)*L.stableTensorMatrix D R Y)
    (fun X X' Y => by simp only [map_add,Matrix.transpose_add,Matrix.add_mul])
    (fun a X Y => by simp only [map_smul,Matrix.transpose_smul,Matrix.smul_mul])
    (fun X Y Y' => by simp only [map_add,Matrix.mul_add])
    (fun a X Y => by simp only [map_smul,Matrix.mul_smul])

/-- Every tensor has the whole phi/Gram equation, without inverting a matrix inclusion. -/
theorem stableTensorPhi_matrix (X : R ⊗[A] L.stableEnd D) :
    L.stableFormsTensorMatrix D R (L.stableTensorPhi D R X)=
      (L.stableTensorMatrix D R X).transpose*L.gram.map (algebraMap A R)*
        L.stableTensorMatrix D R X := by
  have he : (L.stableFormsTensorMatrix D R).compQuadraticMap
      (L.stableTensorPhi D R)=LinearMap.BilinMap.toQuadraticMap (choTensorGramBilinear L D R) := by
    apply _root_.baseChange_ext
    intro Y
    change L.stableFormsTensorMatrix D R (L.stableTensorPhi D R (1 ⊗ₜ[A] Y))=_
    rw [L.stableTensorPhi_tmul D R,L.stableFormsTensorMatrix_tmul D R]
    change (1*1:R) • (Y.val.val.transpose*L.gram*Y.val.val).map (algebraMap A R)=
      (L.stableTensorMatrix D R (1 ⊗ₜ[A] Y)).transpose*
        L.gram.map (algebraMap A R)*L.stableTensorMatrix D R (1 ⊗ₜ[A] Y)
    rw [L.stableTensorMatrix_tmul D R]
    simp only [one_mul,one_smul]
    let φ := algebraMap A R
    have hmul (M N : Matrix (Fin n) (Fin n) A) : (M*N).map φ=M.map φ*N.map φ := by
      simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_mul M N
    change (Y.val.val.transpose*L.gram*Y.val.val).map φ=_
    rw [hmul,hmul]
    rfl
  exact congrArg (fun q : QuadraticMap R (R ⊗[A] L.stableEnd D)
      (Matrix (Fin n) (Fin n) R) => q X) he

/-- Explicit rho(1+X)-h in entire Htilde tensor coordinates. -/
def stableTensorRhoDifference (X : R ⊗[A] L.stableEnd D) :
    R ⊗[A] L.stableForms D :=
  L.stableTensorPhi D R X+L.stableTensorPsi D R X

theorem stableTensorRhoDifference_matrix (X : R ⊗[A] L.stableEnd D) :
    L.stableFormsTensorMatrix D R (L.stableTensorRhoDifference D R X)=
      (1+L.stableTensorMatrix D R X).transpose*L.gram.map (algebraMap A R)*
        (1+L.stableTensorMatrix D R X)-L.gram.map (algebraMap A R) := by
  rw [stableTensorRhoDifference,map_add,L.stableTensorPhi_matrix D R,
    L.stableTensorPsi_matrix D R]
  simp only [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one]
  abel

/-- Restore the fixed h, not just its difference class. -/
theorem stableTensorRho_matrix (X : R ⊗[A] L.stableEnd D) :
    L.gram.map (algebraMap A R)+
      L.stableFormsTensorMatrix D R (L.stableTensorRhoDifference D R X)=
      (1+L.stableTensorMatrix D R X).transpose*L.gram.map (algebraMap A R)*
        (1+L.stableTensorMatrix D R X) := by
  rw [L.stableTensorRhoDifference_matrix D R]
  abel
end LocalDensityMass.BasedLattice
