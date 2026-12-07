import LocalDensityMass.Invariants.InvariantTopNormalization
import LocalDensityMass.Invariants.GramFibreTranslation
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Scalar extension of the ambient bases and the identity evaluation
of the relative Gram determinant on the stable kernel. -/

noncomputable section

open Matrix
open scoped TensorProduct

namespace LocalDensityMass.VolumeMatrices

universe u

variable {A F : Type u} [CommRing A] [CommRing F] [Algebra A F] {n : ℕ}

/-- Symmetric matrices are freely specified by their upper triangular entries. -/
private def symmetricEntries (R : Type u) [CommRing R] (n : ℕ) :
    symmetricLattice R n ≃ₗ[R] ({ij : Fin n × Fin n // ij.1 ≤ ij.2} → R) where
  toFun X ij := X.val ij.val.1 ij.val.2
  invFun x := ⟨fun i j => x ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩,
    Matrix.IsSymm.ext fun i j => by
      congr 1
      apply Subtype.ext
      exact Prod.ext (min_comm j i) (max_comm j i)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change X.val (min i j) (max i j) = X.val i j
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji]
      exact X.property.apply i j
  right_inv x := by
    funext ij
    change x ⟨(min ij.val.1 ij.val.2, max ij.val.1 ij.val.2), _⟩ = x ij
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_left ij.property) (max_eq_right ij.property))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalar extension of the full ambient matrix module. -/
def gramMatrixScalarEquiv :
    F ⊗[A] Matrix (Fin n) (Fin n) A ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  (TensorProduct.piRight A F F (fun _ : Fin n => Fin n → A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      TensorProduct.piRight A F F (fun _ : Fin n => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n =>
        TensorProduct.AlgebraTensorModule.rid A F F)

/-- Integral columns retain their entrywise scalar image. -/
theorem gramMatrixScalarEquiv_one_tmul (X : Matrix (Fin n) (Fin n) A) :
    gramMatrixScalarEquiv ((1 : F) ⊗ₜ[A] X) = X.map (algebraMap A F) := by
  ext i j
  change TensorProduct.AlgebraTensorModule.rid A F F ((1 : F) ⊗ₜ[A] X i j) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  rfl

/-- Scalar extension of the whole symmetric module using its independent entries. -/
def gramSymmetricScalarEquiv : F ⊗[A] symmetricLattice A n ≃ₗ[F] symmetricLattice F n :=
  (symmetricEntries A n).baseChange A F _ _ ≪≫ₗ
    (TensorProduct.piRight A F F
      (fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} => A)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} =>
      TensorProduct.AlgebraTensorModule.rid A F F) ≪≫ₗ
    (symmetricEntries F n).symm

/-- The image of an integral symmetric matrix has the same entrywise scalar map. -/
theorem gramSymmetricScalarEquiv_one_tmul (X : symmetricLattice A n) :
    (gramSymmetricScalarEquiv ((1 : F) ⊗ₜ[A] X)).val = X.val.map (algebraMap A F) := by
  ext i j
  change TensorProduct.AlgebraTensorModule.rid A F F
    ((1 : F) ⊗ₜ[A] X.val (min i j) (max i j)) = algebraMap A F (X.val i j)
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hji, max_eq_left hji, X.property.apply i j]

/-- Determinants in the extended ordered basis are the scalar extensions
of the integral determinants on integral columns. -/
theorem det_baseChange_map_one_tmul {ι : Type*} {M N : Type u} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module F N]
    (b : Module.Basis ι A M) (e : F ⊗[A] M ≃ₗ[F] N) (v : ι → M) :
    ((b.baseChange F).map e).det (fun i => e ((1 : F) ⊗ₜ[A] v i)) =
      algebraMap A F (b.det v) := by
  rw [Module.Basis.det_map]
  have hv : e.symm ∘ (fun i => e ((1 : F) ⊗ₜ[A] v i)) = fun i => (1 : F) ⊗ₜ[A] v i := by
    funext i
    exact e.symm_apply_apply _
  rw [hv, Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  rfl

end LocalDensityMass.VolumeMatrices

namespace LocalDensityMass.BasedLattice

universe u
open VolumeMatrices

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

local instance gramFibreIdentityComparison_inst1 : AddCommGroup (L.stableEnd D) := Module.addCommMonoidToAddCommGroup A
local instance gramFibreIdentityComparison_inst2 : AddCommGroup (L.stableForms D) := Module.addCommMonoidToAddCommGroup A

variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

local notation "d" => n * (n - 1) / 2
local notation "h" => Module.finrank A (symmetricLattice A n)

private def gramFibreSumIndexEquiv (r s : ℕ) :
    (Fin r ⊕ Fin s) ≃ (ULift.{u} (Fin r) ⊕ ULift.{u} (Fin s)) :=
  Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm

/-- The generic matrix basis uses the same ordering as the ambient pullback. -/
def gramFibreMatrixBasis :
    Module.Basis (ULift.{u} (Fin d) ⊕ ULift.{u} (Fin h)) F (Matrix (Fin n) (Fin n) F) :=
  let e := (L.smoothStageBasis (L.stabilizationIndex D)).indexEquiv
    (L.cotangentSplitBasis D m hm)
  ((((L.ambientMatrixBasis).reindex e).baseChange F).map
    gramMatrixScalarEquiv).reindex (gramFibreSumIndexEquiv d h)

/-- The generic symmetric basis is extended from the ambient basis. -/
def gramFibreFormsBasis : Module.Basis (ULift.{u} (Fin h)) F (symmetricLattice F n) :=
  (((L.ambientSymmetricBasis).baseChange F).map
    gramSymmetricScalarEquiv).reindex Equiv.ulift.symm

/-- The generic differential at the identity is the scalar image of the
stable differential followed by the forms inclusion. -/
theorem gramFibreDerivative_one (X : L.stableEnd D) :
    L.gramFibreDerivative 1
      ((L.physicalStableMatrixMap D X).map (algebraMap A F)) =
    gramSymmetricScalarEquiv ((1 : F) ⊗ₜ[A]
      L.stableFormsMatrixMap D (L.stablePsi D X)) := by
  apply Subtype.ext
  rw [gramSymmetricScalarEquiv_one_tmul, ← L.physicalDeltaStableMap_sym D X]
  simp only [gramFibreDerivative, NaiveOrthogonal.Point.one_matrix, Matrix.transpose_one,
    Matrix.one_mul, LinearMap.comp_apply]
  change (L.gram.map (algebraMap A F) * (L.physicalStableMatrixMap D X).map
      (algebraMap A F)) + (L.gram.map (algebraMap A F) *
      (L.physicalStableMatrixMap D X).map (algebraMap A F)).transpose =
    ((L.gram * L.physicalStableMatrixMap D X) +
      (L.gram * L.physicalStableMatrixMap D X).transpose).map (algebraMap A F)
  rw [← Matrix.map_mul]
  ext i j
  exact (map_add (algebraMap A F) _ _).symm

/-- The ordered integral kernel columns followed by the section lifts,
viewed as matrices over the fraction field. -/
def gramFibreIdentityColumns (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    ULift.{u} (Fin d) ⊕ ULift.{u} (Fin h) → Matrix (Fin n) (Fin n) F :=
  fun i => (L.physicalStableMatrixMap D
    (Sum.elim (fun j => (v j).val)
      (fun j => L.stablePsiSection D (L.stableFormsBasis D j))
      ((gramFibreSumIndexEquiv d h).symm i))).map
        (algebraMap A F)

/-- On the stable kernel columns, the generic invariant evaluation
equals the Cho ambient kernel determinant with the section lifts. -/
theorem gramFibreInvariantEvaluation_one_eq_det
    (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    L.gramFibreInvariantEvaluation (L.gramFibreMatrixBasis D m hm)
      L.gramFibreFormsBasis 1 (L.gramFibreIdentityColumns D v) =
      L.ambientKernelDeterminant D m hm v := by
  classical
  let X : Fin h → L.stableEnd D := fun j =>
    L.stablePsiSection D (L.stableFormsBasis D j)
  let C : Fin d ⊕ Fin h → L.stableEnd D := Sum.elim (fun j => (v j).val) X
  let e := gramFibreSumIndexEquiv.{u} d h
  let liftCol (i : ULift.{u} (Fin d) ⊕ ULift.{u} (Fin h)) :=
    (L.physicalStableMatrixMap D (C (e.symm i))).map (algebraMap A F)
  change L.gramFibreInvariantEvaluation (L.gramFibreMatrixBasis D m hm)
    L.gramFibreFormsBasis 1 liftCol = _
  rw [L.gramFibreInvariantEvaluation_one]
  unfold gramFibreRelativeEvaluation
  have hn :
      (L.gramFibreMatrixBasis D m hm).det liftCol =
        algebraMap A F (L.ambientRelativePullback D m hm C) := by
    unfold gramFibreMatrixBasis
    rw [Module.Basis.det_reindex]
    have he : liftCol ∘ e =
        fun i => (L.physicalStableMatrixMap D (C i)).map (algebraMap A F) := by
      funext i
      simp only [liftCol, Function.comp_apply, Equiv.symm_apply_apply]
    rw [he]
    simp_rw [← gramMatrixScalarEquiv_one_tmul]
    exact det_baseChange_map_one_tmul _ _ _
  have hX (j : Fin h) : L.stablePsi D (X j) = L.stableFormsBasis D j :=
    congrArg (fun e : L.stableForms D →ₗ[A] L.stableForms D =>
      e (L.stableFormsBasis D j)) (L.stablePsi_section D)
  have hd :
      (L.gramFibreFormsBasis).det (fun j => L.gramFibreDerivative 1 (liftCol (Sum.inr j))) =
        algebraMap A F (L.ambientFormsMatrix D).det := by
    unfold gramFibreFormsBasis
    rw [Module.Basis.det_reindex]
    change (((L.ambientSymmetricBasis).baseChange F).map
      gramSymmetricScalarEquiv).det (fun j => L.gramFibreDerivative 1
        ((L.physicalStableMatrixMap D (C (Sum.inr j))).map (algebraMap A F))) = _
    simp_rw [L.gramFibreDerivative_one D]
    have hc (j : Fin h) : L.stablePsi D (C (Sum.inr j)) =
        L.stableFormsBasis D j := hX j
    simp_rw [hc]
    rw [det_baseChange_map_one_tmul]
    have hmats : L.ambientSymmetricBasis.toMatrix
        (fun j => L.stableFormsMatrixMap D (L.stableFormsBasis D j)) =
        L.ambientFormsMatrix D := by
      ext i j
      exact (LinearMap.toMatrix_apply (L.stableFormsBasis D)
        L.ambientSymmetricBasis (L.stableFormsMatrixMap D) i j).symm
    rw [Module.Basis.det_apply, hmats]
  exact congrArg₂ (· / ·) hn hd

/-- The identity evaluation on the stable kernel is the integral
invariant generator's evaluation times the inverse comparison scalar. -/
theorem gramFibreInvariantEvaluation_integral
    (v : Fin d → LinearMap.ker (L.stablePsi D)) :
    L.gramFibreInvariantEvaluation (L.gramFibreMatrixBasis D m hm)
      L.gramFibreFormsBasis 1 (L.gramFibreIdentityColumns D v) =
      (L.ambientRelativeScalar D m hm)⁻¹ *
        algebraMap A F (L.invariantTopEvaluation D m hm
          (L.integralInvariantTopForm D m hm) v) :=
  (L.gramFibreInvariantEvaluation_one_eq_det D m hm v).trans
    (L.ambientKernelDeterminant_eq D m hm v)

end LocalDensityMass.BasedLattice
