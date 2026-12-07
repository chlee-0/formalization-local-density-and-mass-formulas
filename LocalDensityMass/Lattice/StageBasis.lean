import LocalDensityMass.Foundations.Representations.Stabilization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Full finite free charts of Cho A-stages. No caller basis or rank certificate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

private def choGramLowerMap : Matrix (Fin n) (Fin n) A →ₗ[A] L.initialEnd :=
  (L.gram.det • (LinearMap.id : Matrix (Fin n) (Fin n) A →ₗ[A] Matrix (Fin n) (Fin n) A)).codRestrict
    L.initialEnd.toSubmodule (fun X => L.initialEnd_gramBound.2 X)

/-- Inclusion of the A-stage into the full matrix module. -/
def smoothStageMatrixMap (m : ℕ) :
    L.smoothStage m →ₗ[A] Matrix (Fin n) (Fin n) A :=
  L.initialEnd.val.toLinearMap.comp (L.smoothStage m).toSubmodule.subtype

/-- Explicit 2det(H) lower map, using both Gram and uniform stage witnesses. -/
def smoothStageMatrixLower (m : ℕ) :
    Matrix (Fin n) (Fin n) A →ₗ[A] L.smoothStage m :=
  ((2:A) • choGramLowerMap L).codRestrict (L.smoothStage m).toSubmodule
    (fun X => L.smoothStage_two_mem m (choGramLowerMap L X))

theorem smoothStageMatrixMap_injective (m : ℕ) :
    Function.Injective (L.smoothStageMatrixMap m) := by
  intro X Y h
  apply Subtype.ext
  apply Subtype.ext
  exact h

/-- Whole matrix composite. No scalar is inverted in A. -/
theorem smoothStageMatrixLower_matrix (m : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    L.smoothStageMatrixMap m (L.smoothStageMatrixLower m X)=
      ((2:A)*L.gram.det) • X := by
  change (2:A) • (L.gram.det • X)=_
  rw [smul_smul]

theorem smoothStageMatrixLower_injective [CharZero A] (m : ℕ) :
    Function.Injective (L.smoothStageMatrixLower m) := by
  intro X Y h
  have he := congrArg (L.smoothStageMatrixMap m) h
  rw [L.smoothStageMatrixLower_matrix,L.smoothStageMatrixLower_matrix] at he
  have hc : (2:A)*L.gram.det≠0 := mul_ne_zero two_ne_zero L.initialEnd_gramBound.1
  ext i j
  have hij := congrFun (congrFun he i) j
  change ((2:A)*L.gram.det)*X i j=((2:A)*L.gram.det)*Y i j at hij
  exact mul_left_cancel₀ hc hij

/-- Both injections give full rank of every source A-stage. -/
theorem smoothStage_finrank [IsDiscreteValuationRing A] [CharZero A] (m : ℕ) :
    Module.finrank A (L.smoothStage m)=Module.finrank A (Matrix (Fin n) (Fin n) A) := by
  letI : Module.Finite A (L.smoothStage m) := L.smoothStage_finite m
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (L.smoothStageMatrixMap_injective m))
    (LinearMap.finrank_le_finrank_of_injective (L.smoothStageMatrixLower_injective m))

/-- Finite free chart, with same matrix-rank index and no caller frame. -/
def smoothStageBasis [IsDiscreteValuationRing A] [CharZero A] (m : ℕ) :
    Module.Basis (Fin (Module.finrank A (Matrix (Fin n) (Fin n) A))) A (L.smoothStage m) := by
  letI : Module.Finite A (L.smoothStage m) := L.smoothStage_finite m
  letI : Module.Free A (L.smoothStage m) := Module.free_of_finite_type_torsion_free' (R:=A) (M:=↥(L.smoothStage m))
  exact (Module.finBasis A (L.smoothStage m)).reindex (finCongr (L.smoothStage_finrank m))
end LocalDensityMass.BasedLattice
