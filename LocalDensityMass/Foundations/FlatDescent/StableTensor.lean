import LocalDensityMass.Lattice.StageBasis
import LocalDensityMass.Lattice.StableFormsBasis
import LocalDensityMass.Foundations.GroupSchemes.StableMaps
import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic

/-! R-left tensor functors. Full matrix inclusions are claimed only for flat R. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]

/-- Scalar extension of stage basis. No receiving flatness is needed for this chart. -/
def stableTensorBasis :
    Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) R
      (R ⊗[A] L.stableEnd D) :=
  (L.smoothStageBasis (L.stabilizationIndex D)).baseChange R

/-- Scalar extension of Htilde basis, with its entire coordinate module. -/
def stableFormsTensorBasis :
    Module.Basis (Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) R
      (R ⊗[A] L.stableForms D) :=
  (L.stableFormsBasis D).baseChange R

/-- Chart coordinates are natural under the receiving scalar map. -/
theorem stableTensorBasis_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D)
    (i : Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) :
    f ((L.stableTensorBasis D R).repr X i)=
      (L.stableTensorBasis D S).repr
        (TensorProduct.map f.toLinearMap LinearMap.id X) i :=
  (L.smoothStageBasis (L.stabilizationIndex D)).map_baseChange_repr f.toLinearMap X i

/-- Same entire Htilde tensor coordinates preserve receiving scalar maps. -/
theorem stableFormsTensorBasis_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (C : R ⊗[A] L.stableForms D)
    (i : Fin (Module.finrank A (VolumeMatrices.symmetricLattice A n))) :
    f ((L.stableFormsTensorBasis D R).repr C i)=
      (L.stableFormsTensorBasis D S).repr
        (TensorProduct.map f.toLinearMap LinearMap.id C) i :=
  (L.stableFormsBasis D).map_baseChange_repr f.toLinearMap C i

/-- Same psi base-changed to arbitrary receiving A-algebra. -/
def stableTensorPsi : R ⊗[A] L.stableEnd D →ₗ[R]
    R ⊗[A] L.stableForms D :=
  (L.stablePsi D).baseChange R

/-- Right exactness, not a flat lift of an arbitrary residue algebra, supplies surjectivity. -/
theorem stableTensorPsi_surjective :
    Function.Surjective (L.stableTensorPsi D R) :=
  LinearMap.baseChange_surjective R (L.stablePsi_surjective D)

theorem stableTensorPsi_tmul (r : R) (X : L.stableEnd D) :
    L.stableTensorPsi D R (r ⊗ₜ[A] X)=r ⊗ₜ[A] L.stablePsi D X := rfl

/-- Whole R-left tensor of integral matrices, with the coefficient map. -/
private def choIntegralMatrixTensorEquiv : R ⊗[A] Matrix (Fin n) (Fin n) A ≃ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (TensorProduct.piRight A R R (fun _ : Fin n => Fin n → A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      TensorProduct.piRight A R R (fun _ : Fin n => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.AlgebraTensorModule.rid A R R)

/-- Canonical matrix action of the tensor functor, not a recomputed receiver kernel. -/
def stableTensorMatrix : R ⊗[A] L.stableEnd D →ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (choIntegralMatrixTensorEquiv (A:=A) (n:=n) R).toLinearMap.comp
    ((L.smoothStageMatrixMap (L.stabilizationIndex D)).baseChange R)

theorem stableTensorMatrix_tmul (r : R) (X : L.stableEnd D) :
    L.stableTensorMatrix D R (r ⊗ₜ[A] X)=
      r • X.val.val.map (algebraMap A R) := by
  ext i j
  change (TensorProduct.AlgebraTensorModule.rid A R R) (r ⊗ₜ[A] X.val.val i j)=
    r*algebraMap A R (X.val.val i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

/-- Only flat receivers inherit the stage inclusion. No all-ring injection is asserted. -/
theorem stableTensorMatrix_injective [Module.Flat A R] :
    Function.Injective (L.stableTensorMatrix D R) := by
  exact (choIntegralMatrixTensorEquiv (A:=A) (n:=n) R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap
      (L.smoothStageMatrixMap (L.stabilizationIndex D))
      (L.smoothStageMatrixMap_injective (L.stabilizationIndex D)))

/-- Htilde tensor maps through both H0/symmetric inclusions to full matrices. -/
def stableFormsTensorMatrix : R ⊗[A] L.stableForms D →ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (choIntegralMatrixTensorEquiv (A:=A) (n:=n) R).toLinearMap.comp
    (((VolumeMatrices.symmetricLattice A n).subtype.comp
      (L.stableFormsMatrixMap D)).baseChange R)

theorem stableFormsTensorMatrix_tmul (r : R) (C : L.stableForms D) :
    L.stableFormsTensorMatrix D R (r ⊗ₜ[A] C)=
      r • C.val.val.val.map (algebraMap A R) := by
  ext i j
  change (TensorProduct.AlgebraTensorModule.rid A R R) (r ⊗ₜ[A] C.val.val.val i j)=
    r*algebraMap A R (C.val.val.val i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

/-- Only flat receivers inherit the whole Htilde inclusion. -/
theorem stableFormsTensorMatrix_injective [Module.Flat A R] :
    Function.Injective (L.stableFormsTensorMatrix D R) := by
  exact (choIntegralMatrixTensorEquiv (A:=A) (n:=n) R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap
      ((VolumeMatrices.symmetricLattice A n).subtype.comp
        (L.stableFormsMatrixMap D))
      (Subtype.coe_injective.comp (L.stableFormsMatrixMap_injective D)))

/-- Every tensor satisfies the whole psi/Gram triangle. No matrix inclusion is inverted. -/
theorem stableTensorPsi_matrix (Z : R ⊗[A] L.stableEnd D) :
    L.stableFormsTensorMatrix D R (L.stableTensorPsi D R Z)=
      L.gram.map (algebraMap A R)*L.stableTensorMatrix D R Z+
        (L.stableTensorMatrix D R Z).transpose*L.gram.map (algebraMap A R) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Matrix.transpose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  | add X Y hX hY =>
      simp only [map_add,hX,hY,Matrix.transpose_add,Matrix.mul_add,Matrix.add_mul]
      abel
  | tmul r X =>
      rw [L.stableTensorPsi_tmul D R,L.stableFormsTensorMatrix_tmul D R,
        L.stableTensorMatrix_tmul D R]
      let φ := algebraMap A R
      change r • ((L.gram*X.val.val+X.val.val.transpose*L.gram).map φ)=_
      have hmul (M N : Matrix (Fin n) (Fin n) A) : (M*N).map φ=M.map φ*N.map φ := by
        simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_mul M N
      have hadd (M N : Matrix (Fin n) (Fin n) A) : (M+N).map φ=M.map φ+N.map φ := by
        simpa only [RingHom.mapMatrix_apply] using φ.mapMatrix.map_add M N
      have ht : X.val.val.transpose.map φ=(X.val.val.map φ).transpose := rfl
      rw [hadd,hmul,hmul,ht]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_smul,smul_add,φ]
end LocalDensityMass.BasedLattice
