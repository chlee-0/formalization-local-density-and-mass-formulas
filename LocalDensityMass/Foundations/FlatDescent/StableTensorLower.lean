import LocalDensityMass.Foundations.FlatDescent.StableTensor

/-! Same checked 2det(H) lower map on the stable tensor lattice. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)
  [IsDiscreteValuationRing A] [CharZero A]
  {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)
  (R : Type u) [CommRing R] [Algebra A R]

private def choLowerMatrixTensorEquiv : R ⊗[A] Matrix (Fin n) (Fin n) A ≃ₗ[R]
    Matrix (Fin n) (Fin n) R :=
  (TensorProduct.piRight A R R (fun _ : Fin n => Fin n → A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.piRight A R R (fun _ : Fin n => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n => TensorProduct.AlgebraTensorModule.rid A R R)

private theorem choLowerMatrixTensorEquiv_tmul (r : R) (M : Matrix (Fin n) (Fin n) A) :
    choLowerMatrixTensorEquiv (A:=A) (n:=n) R (r ⊗ₜ[A] M)=r • M.map (algebraMap A R) := by
  ext i j
  change (TensorProduct.AlgebraTensorModule.rid A R R) (r ⊗ₜ[A] M i j)=
    r*algebraMap A R (M i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_comm]

private theorem choStableLower_left (Z : L.stableEnd D) :
    L.smoothStageMatrixLower (L.stabilizationIndex D)
      (L.smoothStageMatrixMap (L.stabilizationIndex D) Z)=
        ((2:A)*L.gram.det) • Z := by
  apply L.smoothStageMatrixMap_injective (L.stabilizationIndex D)
  exact (L.smoothStageMatrixLower_matrix (L.stabilizationIndex D)
    (L.smoothStageMatrixMap (L.stabilizationIndex D) Z)).trans
      (((L.smoothStageMatrixMap (L.stabilizationIndex D)).map_smul
        ((2:A)*L.gram.det) Z).symm)

/-- Base change the same lower map. No receiving denominator is inverted. -/
def stableTensorMatrixLower : Matrix (Fin n) (Fin n) R →ₗ[R]
    R ⊗[A] L.stableEnd D :=
  ((L.smoothStageMatrixLower (L.stabilizationIndex D)).baseChange R).comp
    (choLowerMatrixTensorEquiv (A:=A) (n:=n) R).symm.toLinearMap

/-- The exact A-lower image and coefficient occur on every pure tensor. -/
theorem stableTensorMatrixLower_tmul (r : R) (M : Matrix (Fin n) (Fin n) A) :
    L.stableTensorMatrixLower D R (r • M.map (algebraMap A R))=
      r ⊗ₜ[A] L.smoothStageMatrixLower (L.stabilizationIndex D) M := by
  have he : (choLowerMatrixTensorEquiv (A:=A) (n:=n) R).symm
      (r • M.map (algebraMap A R))=r ⊗ₜ[A] M := by
    apply (choLowerMatrixTensorEquiv (A:=A) (n:=n) R).injective
    rw [LinearEquiv.apply_symm_apply,choLowerMatrixTensorEquiv_tmul]
  change (L.smoothStageMatrixLower (L.stabilizationIndex D)).baseChange R
    ((choLowerMatrixTensorEquiv (A:=A) (n:=n) R).symm (r • M.map (algebraMap A R)))=_
  rw [he]
  rfl

/-- The matrix composite is exactly scalar multiplication by 2det(H). -/
theorem stableTensorMatrixLower_matrix (M : Matrix (Fin n) (Fin n) R) :
    L.stableTensorMatrix D R (L.stableTensorMatrixLower D R M)=
      algebraMap A R ((2:A)*L.gram.det) • M := by
  obtain ⟨Z,rfl⟩ := (choLowerMatrixTensorEquiv (A:=A) (n:=n) R).surjective M
  induction Z using TensorProduct.induction_on with
  | zero => simp only [map_zero,smul_zero]
  | add Z W hZ hW => simp only [map_add,hZ,hW,smul_add]
  | tmul r X =>
      rw [choLowerMatrixTensorEquiv_tmul,L.stableTensorMatrixLower_tmul D R]
      calc
        _ = r • (L.smoothStageMatrixMap (L.stabilizationIndex D)
            (L.smoothStageMatrixLower (L.stabilizationIndex D) X)).map
              (algebraMap A R) :=
          L.stableTensorMatrix_tmul D R r
            (L.smoothStageMatrixLower (L.stabilizationIndex D) X)
        _ = algebraMap A R ((2:A)*L.gram.det) •
            (r • X.map (algebraMap A R)) := by
          rw [L.smoothStageMatrixLower_matrix]
          ext i j
          change r*algebraMap A R (((2:A)*L.gram.det)*X i j)=
            algebraMap A R ((2:A)*L.gram.det)*(r*algebraMap A R (X i j))
          rw [map_mul]
          ac_rfl

/-- The other composite is also the same scalar,proved over A before base change. -/
theorem stableTensorMatrix_matrixLower (X : R ⊗[A] L.stableEnd D) :
    L.stableTensorMatrixLower D R (L.stableTensorMatrix D R X)=
      algebraMap A R ((2:A)*L.gram.det) • X := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero,smul_zero]
  | add X Y hX hY => simp only [map_add,hX,hY,smul_add]
  | tmul r X =>
      rw [L.stableTensorMatrix_tmul D R]
      change L.stableTensorMatrixLower D R
        (r • (L.smoothStageMatrixMap (L.stabilizationIndex D) X).map
          (algebraMap A R))=_
      have h1 : L.stableTensorMatrixLower D R
          (r • (L.smoothStageMatrixMap (L.stabilizationIndex D) X).map
            (algebraMap A R))=
          (r ⊗ₜ[A] (L.smoothStageMatrixLower (L.stabilizationIndex D)
            (L.smoothStageMatrixMap (L.stabilizationIndex D) X) :
              L.stableEnd D) : R ⊗[A] L.stableEnd D) :=
        L.stableTensorMatrixLower_tmul D R r
          (L.smoothStageMatrixMap (L.stabilizationIndex D) X)
      have h2 : (r ⊗ₜ[A] (L.smoothStageMatrixLower (L.stabilizationIndex D)
          (L.smoothStageMatrixMap (L.stabilizationIndex D) X) :
            L.stableEnd D) : R ⊗[A] L.stableEnd D)=
          r ⊗ₜ[A] (((2:A)*L.gram.det) • X) :=
        congrArg (fun Y : L.stableEnd D => (r ⊗ₜ[A] Y : R ⊗[A] L.stableEnd D))
          (choStableLower_left L D X)
      have h3 : (r ⊗ₜ[A] (((2:A)*L.gram.det) • X) : R ⊗[A] L.stableEnd D)=
          ((2:A)*L.gram.det) • (r ⊗ₜ[A] X) := TensorProduct.tmul_smul _ _ _
      exact h1.trans (h2.trans (h3.trans
        (IsScalarTower.algebraMap_smul R ((2:A)*L.gram.det) (r ⊗ₜ[A] X)).symm))

/-- The same whole matrix inclusion preserves every receiving algebra map. -/
theorem stableTensorMatrix_natural {S : Type u} [CommRing S] [Algebra A S]
    (f : R →ₐ[A] S) (X : R ⊗[A] L.stableEnd D) :
    L.stableTensorMatrix D S
      (TensorProduct.map f.toLinearMap LinearMap.id X)=
        (L.stableTensorMatrix D R X).map f := by
  induction X using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
      ext i j
      exact f.map_zero.symm
  | add X Y hX hY =>
      rw [map_add,map_add,hX,hY,map_add]
      ext i j
      exact (f.map_add _ _).symm
  | tmul r X =>
      rw [TensorProduct.map_tmul,L.stableTensorMatrix_tmul D S,
        L.stableTensorMatrix_tmul D R]
      ext i j
      change f r*algebraMap A S (X.val.val i j)=
        f (r*algebraMap A R (X.val.val i j))
      rw [map_mul,AlgHom.commutes]
end LocalDensityMass.BasedLattice
