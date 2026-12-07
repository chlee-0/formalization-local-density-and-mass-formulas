import LocalDensityMass.Lattice.HyperbolicOnePlaneSplitting
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! The full norm-to-residue projections in the summand coordinates
of the one-plane extension. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing T] [Algebra A T] [Algebra κ T] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)
attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "Σ" => hyperbolicOnePlaneSplitting D L s
local notation "Bₗ" i:max => L.normLattice D.uniformizer i
local notation "Bₘ" i:max => normLattice (M) D.uniformizer i
local notation "Vₗ" i:max => L.Residual D i
local notation "Vₘ" i:max => Residual D (M) i
local notation "Plane" R:max => (Fin 2 → R)

/-- The old norm and scaled plane summands on the full receiving norm tensor. -/
def hyperbolicNormTensorEquiv (i : ℕ) :
    ((T ⊗[A] Bₗ i) × (T ⊗[A] Plane A)) ≃ₗ[T] T ⊗[A] Bₘ i :=
  (TensorProduct.prodRight A T T (Bₗ i) (Plane A)).symm ≪≫ₗ
    (Σ.normEquiv i).baseChange A T _ _

/-- Away from the plane's scale, the receiving quotient has only the old summand. -/
def hyperbolicResidualTensorEquivOff (i : ℕ) (hi : i ≠ s) :
    T ⊗[κ] Vₘ i ≃ₗ[T] T ⊗[κ] Vₗ i :=
  (Σ.residualEquivOff i hi).baseChange κ T _ _

/-- At the plane's scale, the receiving quotient also has the two plane coordinates. -/
def hyperbolicResidualTensorEquivAt :
    T ⊗[κ] Vₘ s ≃ₗ[T] (T ⊗[κ] Vₗ s) × Plane T :=
  (Σ.residualEquivAt).baseChange κ T _ _ ≪≫ₗ
    TensorProduct.prodRight κ T T (Vₗ s) (Plane κ) ≪≫ₗ
    (LinearEquiv.refl T (T ⊗[κ] Vₗ s)).prodCongr (TensorProduct.piScalarRight κ T T (Fin 2))

variable [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- The quotient projection away from the added scale discards the plane. -/
theorem hyperbolicResidueProjection_off (i : ℕ) (hi : i ≠ s)
    (w : (T ⊗[A] Bₗ i) × (T ⊗[A] Plane A)) :
    L.hyperbolicResidualTensorEquivOff D s i hi
      ((M).residueTensorProjection D i (L.hyperbolicNormTensorEquiv D s i w)) =
      L.residueTensorProjection D i w.1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let distribute := TensorProduct.prodRight A T T (Bₗ i) (Plane A)
  obtain ⟨z, rfl⟩ := distribute.surjective w
  change L.hyperbolicResidualTensorEquivOff D s i hi
    ((M).residueTensorProjection D i
      ((Σ.normEquiv i).baseChange A T _ _ (distribute.symm (distribute z)))) =
    L.residueTensorProjection D i (distribute z).1
  rw [distribute.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero]
  | add z z' hz hz' => simp only [map_add, Prod.fst_add, hz, hz']
  | tmul a x =>
    change (Σ.residualEquivOff i hi).baseChange κ T _ _
      ((M).residueTensorProjection D i ((Σ.normEquiv i).baseChange A T _ _ (a ⊗ₜ[A] x))) =
      L.residueTensorProjection D i (a ⊗ₜ[A] x.1)
    rw [LinearEquiv.baseChange_tmul, (M).residueTensorProjection_tmul,
      LinearEquiv.baseChange_tmul, Σ.residualEquivOff_mk, L.residueTensorProjection_tmul]

/-- The quotient projection at the added scale keeps the reduced plane coordinates. -/
theorem hyperbolicResidueProjection_at
    (w : (T ⊗[A] Bₗ s) × (T ⊗[A] Plane A)) :
    L.hyperbolicResidualTensorEquivAt D s
      ((M).residueTensorProjection D s (L.hyperbolicNormTensorEquiv D s s w)) =
      (L.residueTensorProjection D s w.1, TensorProduct.piScalarRight A T T (Fin 2) w.2) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let distribute := TensorProduct.prodRight A T T (Bₗ s) (Plane A)
  obtain ⟨z, rfl⟩ := distribute.surjective w
  change L.hyperbolicResidualTensorEquivAt D s
    ((M).residueTensorProjection D s
      ((Σ.normEquiv s).baseChange A T _ _ (distribute.symm (distribute z)))) =
    (L.residueTensorProjection D s (distribute z).1,
      TensorProduct.piScalarRight A T T (Fin 2) (distribute z).2)
  rw [distribute.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero] <;> rfl
  | add z z' hz hz' =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, hz, hz'] <;> rfl
  | tmul a x =>
    simp only [hyperbolicResidualTensorEquivAt, distribute, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, (M).residueTensorProjection_tmul, Σ.residualEquivAt_mk,
      TensorProduct.prodRight_tmul, L.residueTensorProjection_tmul, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
    refine Prod.ext rfl ?_
    funext j
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def]
    exact congrArg (fun t : T => t * a) (IsScalarTower.algebraMap_apply A κ T (x.2 j)).symm

end LocalDensityMass.BasedLattice
