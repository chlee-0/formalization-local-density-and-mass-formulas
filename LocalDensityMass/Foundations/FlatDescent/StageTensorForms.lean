import LocalDensityMass.Foundations.FlatDescent.StageTensorPhiBar
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-! Whole H0, restricted psi, phi and their receiving matrix equations. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
local instance : AddCommGroup L.initialForms := Module.addCommMonoidToAddCommGroup A
local instance (m : ℕ) : AddCommGroup (L.smoothStage m) := Module.addCommMonoidToAddCommGroup A

private def choStageFormsCross (m : ℕ) : L.smoothStage m →ₗ[A]
    L.smoothStage m →ₗ[A] L.initialForms :=
  LinearMap.mk₂ A
    (fun X Y => L.initialPsi (L.initialAdjoint X.val*Y.val))
    (fun X X' Y => by
      change L.initialPsi (L.initialAdjoint (X.val+X'.val)*Y.val)=_
      rw [map_add,add_mul,map_add])
    (fun a X Y => by
      change L.initialPsi (L.initialAdjoint (a • X.val)*Y.val)=_
      rw [map_smul,smul_mul_assoc,map_smul])
    (fun X Y Y' => by
      change L.initialPsi (L.initialAdjoint X.val*(Y.val+Y'.val))=_
      rw [mul_add,map_add])
    (fun a X Y => by
      change L.initialPsi (L.initialAdjoint X.val*(a • Y.val))=_
      rw [mul_smul_comm,map_smul])

/-- Phi on EACH stage has its whole H0 codomain. -/
def smoothStagePhiQuadratic (m : ℕ) :
    QuadraticMap A (L.smoothStage m) L.initialForms where
  toFun X := L.initialPhi X.val
  toFun_smul a X := L.initialPhi_smul a X.val
  exists_companion' := ⟨choStageFormsCross L m,fun X Y => L.initialPhi_add X.val Y.val⟩

/-- The entire companion is psi(adX*Y), without dividing by two. -/
theorem smoothStagePhiQuadratic_polar (m : ℕ) (X Y : L.smoothStage m) :
    (L.smoothStagePhiQuadratic m).polarBilin X Y=
      L.initialPsi (L.initialAdjoint X.val*Y.val) := by
  have hadd : L.smoothStagePhiQuadratic m (X+Y)=
      L.smoothStagePhiQuadratic m X+L.smoothStagePhiQuadratic m Y+
        L.initialPsi (L.initialAdjoint X.val*Y.val) := by
    simpa only [smoothStagePhiQuadratic,QuadraticMap.coe_mk,NonUnitalSubalgebra.coe_add] using
      L.initialPhi_add X.val Y.val
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,hadd,sub_sub,add_sub_cancel_left]

/-- The previous-stage quotient projection recovers the same phi-bar. -/
theorem smoothStagePhiBar_projection (m : ℕ) :
    ((LinearMap.range (L.smoothStagePsi m)).mkQ).compQuadraticMap
      (L.smoothStagePhiQuadratic m)=L.smoothStagePhiBarQuadratic m := by
  apply QuadraticMap.ext
  intro X
  rfl

variable [IsDiscreteValuationRing A] [CharZero A]
  (R : Type u) [CommRing R] [Algebra A R]

/-- Integral ordered-basis extension of phi to the whole H0 tensor. -/
def smoothStageTensorPhi (m : ℕ) : QuadraticMap R (R ⊗[A] L.smoothStage m)
    (R ⊗[A] L.initialForms) :=
  LinearMap.BilinMap.toQuadraticMap
    (((L.smoothStagePhiQuadratic m).toBilin (L.smoothStageBasis m)).baseChange R)

theorem smoothStageTensorPhi_tmul (m : ℕ) (r : R) (X : L.smoothStage m) :
    L.smoothStageTensorPhi R m (r ⊗ₜ[A] X)=
      (r*r) ⊗ₜ[A] L.initialPhi X.val := by
  rw [smoothStageTensorPhi,LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinMap.baseChange_tmul]
  have h : ((L.smoothStagePhiQuadratic m).toBilin (L.smoothStageBasis m)) X X=
      L.smoothStagePhiQuadratic m X :=
    congrArg (fun q : QuadraticMap A (L.smoothStage m) L.initialForms => q X)
      ((L.smoothStagePhiQuadratic m).toQuadraticMap_toBilin (L.smoothStageBasis m))
  rw [h]
  rfl

/-- Same restricted psi, base-changed without a receiver flatness premise. -/
def smoothStageTensorPsi (m : ℕ) :
    R ⊗[A] L.smoothStage m →ₗ[R] R ⊗[A] L.initialForms :=
  (L.smoothStagePsi m).baseChange R

theorem smoothStageTensorPsi_tmul (m : ℕ) (r : R) (X : L.smoothStage m) :
    L.smoothStageTensorPsi R m (r ⊗ₜ[A] X)=r ⊗ₜ[A] L.initialPsi X.val := rfl

/-- Whole quotient projection commutes with the quadratic scalar extension. -/
theorem smoothStageTensorPhiBar_projection (m : ℕ) (X : R ⊗[A] L.smoothStage m) :
    ((LinearMap.range (L.smoothStagePsi m)).mkQ.baseChange R)
      (L.smoothStageTensorPhi R m X)=L.smoothStageTensorPhiBar R m X := by
  have he : ((LinearMap.range (L.smoothStagePsi m)).mkQ.baseChange R).compQuadraticMap
      (L.smoothStageTensorPhi R m)=L.smoothStageTensorPhiBar R m := by
    apply _root_.baseChange_ext
    intro Y
    change ((LinearMap.range (L.smoothStagePsi m)).mkQ.baseChange R)
      (L.smoothStageTensorPhi R m (1 ⊗ₜ[A] Y))=_
    rw [L.smoothStageTensorPhi_tmul,L.smoothStageTensorPhiBar_tmul]
    rfl
  exact congrArg (fun q : QuadraticMap R (R ⊗[A] L.smoothStage m)
    (R ⊗[A] (L.initialForms ⧸ LinearMap.range (L.smoothStagePsi m))) => q X) he

/-- Tensor right-exactness gives a same-stage psi preimage, not a caller lift. -/
theorem smoothStageTensor_quotient_zero_iff (m : ℕ) (C : R ⊗[A] L.initialForms) :
    ((LinearMap.range (L.smoothStagePsi m)).mkQ.baseChange R) C=0 ↔
      ∃ Z : R ⊗[A] L.smoothStage m,L.smoothStageTensorPsi R m Z=C := by
  exact (_root_.lTensor_exact R (LinearMap.exact_map_mkQ_range (L.smoothStagePsi m))
    (Submodule.mkQ_surjective (LinearMap.range (L.smoothStagePsi m)))) C

/-- The receiving quotient equation is exact phi in the restricted psi image. -/
theorem smoothStageTensorPhiBar_eq_zero_iff (m : ℕ) (X : R ⊗[A] L.smoothStage m) :
    L.smoothStageTensorPhiBar R m X=0 ↔
      ∃ Z : R ⊗[A] L.smoothStage m,
        L.smoothStageTensorPsi R m Z=L.smoothStageTensorPhi R m X := by
  rw [←L.smoothStageTensorPhiBar_projection,L.smoothStageTensor_quotient_zero_iff]

private def choStageIntegralMatrixTensorEquiv : R ⊗[A] Matrix (Fin n) (Fin n) A ≃ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (TensorProduct.piRight A R R (fun _ : Fin n => Fin n → A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.piRight A R R (fun _ : Fin n => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.AlgebraTensorModule.rid A R R)

/-- The stage matrix inclusion is extended. No receiver kernel is recomputed. -/
def smoothStageTensorMatrix (m : ℕ) : R ⊗[A] L.smoothStage m →ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (choStageIntegralMatrixTensorEquiv (A:=A) (n:=n) R).toLinearMap.comp
    ((L.smoothStageMatrixMap m).baseChange R)

theorem smoothStageTensorMatrix_tmul (m : ℕ) (r : R) (X : L.smoothStage m) :
    L.smoothStageTensorMatrix R m (r ⊗ₜ[A] X)=r • X.val.val.map (algebraMap A R) := by
  ext i j
  change (TensorProduct.AlgebraTensorModule.rid A R R) (r ⊗ₜ[A] X.val.val i j)=
    r*algebraMap A R (X.val.val i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

/-- Only explicit flat receivers inherit the matrix injection. -/
theorem smoothStageTensorMatrix_injective [Module.Flat A R] (m : ℕ) :
    Function.Injective (L.smoothStageTensorMatrix R m) :=
  (choStageIntegralMatrixTensorEquiv (A:=A) (n:=n) R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (L.smoothStageMatrixMap m)
      (L.smoothStageMatrixMap_injective m))

/-- Whole H0 retains both subtype inclusions into full integral matrices. -/
def initialFormsTensorMatrix : R ⊗[A] L.initialForms →ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (choStageIntegralMatrixTensorEquiv (A:=A) (n:=n) R).toLinearMap.comp
    (((VolumeMatrices.symmetricLattice A n).subtype.comp L.initialForms.subtype).baseChange R)

theorem initialFormsTensorMatrix_tmul (r : R) (C : L.initialForms) :
    L.initialFormsTensorMatrix R (r ⊗ₜ[A] C)=r • C.val.val.map (algebraMap A R) := by
  ext i j
  change (TensorProduct.AlgebraTensorModule.rid A R R) (r ⊗ₜ[A] C.val.val i j)=
    r*algebraMap A R (C.val.val i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

/-- Whole H0 matrix injection is asserted ONLY for an explicitly flat receiver. -/
theorem initialFormsTensorMatrix_injective [Module.Flat A R] :
    Function.Injective (L.initialFormsTensorMatrix R) := by
  have hi : Function.Injective
      ((VolumeMatrices.symmetricLattice A n).subtype.comp L.initialForms.subtype) := by
    intro C E h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  exact (choStageIntegralMatrixTensorEquiv (A:=A) (n:=n) R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap
      ((VolumeMatrices.symmetricLattice A n).subtype.comp L.initialForms.subtype) hi)

private def choStageGramBilinear (m : ℕ) : (R ⊗[A] L.smoothStage m) →ₗ[R]
    (R ⊗[A] L.smoothStage m) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  LinearMap.mk₂ R (fun X Y => (L.smoothStageTensorMatrix R m X).transpose*
    L.gram.map (algebraMap A R)*L.smoothStageTensorMatrix R m Y)
    (fun X X' Y => by simp only [map_add,Matrix.transpose_add,Matrix.add_mul])
    (fun a X Y => by simp only [map_smul,Matrix.transpose_smul,Matrix.smul_mul])
    (fun X Y Y' => by simp only [map_add,Matrix.mul_add])
    (fun a X Y => by simp only [map_smul,Matrix.mul_smul])

/-- Every receiving tensor has the full H0 phi/Gram equation. -/
theorem smoothStageTensorPhi_matrix (m : ℕ) (X : R ⊗[A] L.smoothStage m) :
    L.initialFormsTensorMatrix R (L.smoothStageTensorPhi R m X)=
      (L.smoothStageTensorMatrix R m X).transpose*L.gram.map (algebraMap A R)*
        L.smoothStageTensorMatrix R m X := by
  have he : (L.initialFormsTensorMatrix R).compQuadraticMap (L.smoothStageTensorPhi R m)=
      LinearMap.BilinMap.toQuadraticMap (choStageGramBilinear L R m) := by
    apply _root_.baseChange_ext
    intro Y
    change L.initialFormsTensorMatrix R (L.smoothStageTensorPhi R m (1 ⊗ₜ[A] Y))=_
    rw [L.smoothStageTensorPhi_tmul,L.initialFormsTensorMatrix_tmul,
      LinearMap.BilinMap.toQuadraticMap_apply]
    simp only [choStageGramBilinear,LinearMap.mk₂_apply]
    rw [L.smoothStageTensorMatrix_tmul]
    change (1*1:R) • (Y.val.val.transpose*L.gram*Y.val.val).map (algebraMap A R)=_
    simp only [one_mul,one_smul]
    let φ := algebraMap A R
    have hmul (M N : Matrix (Fin n) (Fin n) A) : (M*N).map φ=M.map φ*N.map φ := by
      simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_mul M N
    change (Y.val.val.transpose*L.gram*Y.val.val).map φ=_
    rw [hmul,hmul]
    rfl
  exact congrArg (fun q : QuadraticMap R (R ⊗[A] L.smoothStage m)
    (Matrix (Fin n) (Fin n) R) => q X) he

/-- The full receiving psi matrix equation holds without flatness. -/
theorem smoothStageTensorPsi_matrix (m : ℕ) (X : R ⊗[A] L.smoothStage m) :
    L.initialFormsTensorMatrix R (L.smoothStageTensorPsi R m X)=
      L.gram.map (algebraMap A R)*L.smoothStageTensorMatrix R m X+
        (L.smoothStageTensorMatrix R m X).transpose*L.gram.map (algebraMap A R) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,Matrix.transpose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add]
  | add X Y hX hY => simp only [map_add,Matrix.transpose_add,Matrix.mul_add,Matrix.add_mul,hX,hY];abel
  | tmul r X =>
      rw [L.smoothStageTensorPsi_tmul,L.initialFormsTensorMatrix_tmul,
        L.smoothStageTensorMatrix_tmul]
      change r • (L.gram*X.val.val+X.val.val.transpose*L.gram).map (algebraMap A R)=_
      have hm (M N : Matrix (Fin n) (Fin n) A) :
          (M*N).map (algebraMap A R)=M.map (algebraMap A R)*N.map (algebraMap A R) := by
        simpa only [RingHom.mapMatrix_apply] using (algebraMap A R).mapMatrix.map_mul M N
      have ha (M N : Matrix (Fin n) (Fin n) A) :
          (M+N).map (algebraMap A R)=M.map (algebraMap A R)+N.map (algebraMap A R) := by
        simpa only [RingHom.mapMatrix_apply] using (algebraMap A R).mapMatrix.map_add M N
      rw [ha,hm,hm]
      simp only [smul_add,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul]
      rfl

/-- An isometry equation yields a real same-stage psi witness. -/
theorem smoothStageTensorPhiBar_zero_of_isometry [Module.Flat A R] (m : ℕ)
    (X : R ⊗[A] L.smoothStage m)
    (h : (1+L.smoothStageTensorMatrix R m X).transpose*L.gram.map (algebraMap A R)*
      (1+L.smoothStageTensorMatrix R m X)=L.gram.map (algebraMap A R)) :
    L.smoothStageTensorPhiBar R m X=0 := by
  apply (L.smoothStageTensorPhiBar_eq_zero_iff R m X).mpr
  refine ⟨-X,?_⟩
  apply L.initialFormsTensorMatrix_injective R
  rw [map_neg,map_neg,L.smoothStageTensorPsi_matrix,L.smoothStageTensorPhi_matrix]
  simp only [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one] at h
  let G := L.gram.map (algebraMap A R)
  let M := L.smoothStageTensorMatrix R m X
  have hz : G*M+M.transpose*G+M.transpose*G*M=0 := by
    apply add_left_cancel (a:=G)
    calc
      _=(G+M.transpose*G)+(G*M+M.transpose*G*M) := by abel
      _=G := h
      _=G+0 := (add_zero G).symm
  change -(G*M+M.transpose*G)=M.transpose*G*M
  calc
    _=-(G*M+M.transpose*G)+(G*M+M.transpose*G+M.transpose*G*M) := by rw [hz,add_zero]
    _=_ := by abel
end LocalDensityMass.BasedLattice
