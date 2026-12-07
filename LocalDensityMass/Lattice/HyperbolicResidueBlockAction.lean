import LocalDensityMass.Lattice.HyperbolicChangedNormAction
import LocalDensityMass.Lattice.HyperbolicResidueProjection

/-! The induced action on each whole canonical quotient in the one-plane
extension of Lemma `lem:beta-hyperbolic-extension`. -/

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing T] [Algebra A T] [Algebra κ T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "Σ" => hyperbolicOnePlaneSplitting D L s
local notation "Bₗ" i:max => L.normLattice D.uniformizer i
local notation "Bₘ" i:max => normLattice (M) D.uniformizer i
local notation "Vₗ" i:max => L.Residual D i
local notation "Vₘ" i:max => Residual D (M) i
local notation "Plane" R:max => (Fin 2 → R)
local notation "extend" => L.hyperbolicNaivePoint D (fun _ : Fin 1 => s)

/-- The full norm coordinates use the two inclusions. -/
private theorem hyperbolicNormTensorEquiv_apply (i : ℕ)
    (w : (T ⊗[A] Bₗ i) × (T ⊗[A] Plane A)) :
    L.hyperbolicNormTensorEquiv D s i w =
      (L.hyperbolicOldNormMap D s i).baseChange T w.1 +
        (L.hyperbolicPlaneNormMap D s i).baseChange T w.2 := by
  let distribute := TensorProduct.prodRight A T T (Bₗ i) (Plane A)
  let E := Σ.normEquiv i
  obtain ⟨z, rfl⟩ := distribute.surjective w
  change E.baseChange A T _ _ (distribute.symm (distribute z)) = _
  rw [distribute.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
  | add z z' hz hz' =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, hz, hz']
    exact add_add_add_comm _ _ _ _
  | tmul a x =>
    simp only [distribute, TensorProduct.prodRight_tmul, LinearEquiv.baseChange_tmul,
      LinearMap.baseChange_tmul]
    change a ⊗ₜ[A] E x = a ⊗ₜ[A] E (x.1, 0) + a ⊗ₜ[A] E (0, x.2)
    have hx : (x.1, 0) + (0, x.2) = x := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    rw [← TensorProduct.tmul_add, ← E.map_add, hx]

variable {S : Type u} [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [IsAdicComplete (maximalIdeal A) A] [Algebra S T] [IsScalarTower A S T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

private theorem hyperbolicChangedNormTensorEquiv_apply (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram S)
    (w : (T ⊗[A] Bₗ i) × (T ⊗[A] Plane A)) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (M).changedNormTensorEquiv D i (extend p) (L.hyperbolicNormTensorEquiv D s i w) =
      L.hyperbolicNormTensorEquiv D s i (L.changedNormTensorEquiv D i p w.1, w.2) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rw [L.hyperbolicNormTensorEquiv_apply D s i w, map_add,
    L.hyperbolicChangedOldNorm_action D s i p w.1,
    L.hyperbolicChangedPlaneNorm_action D s i p w.2,
    L.hyperbolicNormTensorEquiv_apply D s i (L.changedNormTensorEquiv D i p w.1, w.2)]

/-- Away from the added scale, the action on the old quotient is the
whole induced action. -/
theorem hyperbolicChangedResidual_action_off (i : ℕ) (hi : i ≠ s)
    (p : NaiveOrthogonal.Point L.gram S) (z : T ⊗[κ] Vₘ i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.hyperbolicResidualTensorEquivOff D s i hi
        ((M).changedResidualTensorEquiv D i (extend p) z) =
      L.changedResidualTensorEquiv D i p (L.hyperbolicResidualTensorEquivOff D s i hi z) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨y, rfl⟩ := (M).residueTensorProjection_surjective D i z
  obtain ⟨w, rfl⟩ := (L.hyperbolicNormTensorEquiv D s i).surjective y
  rw [(M).changedResidualTensorEquiv_projection D i (extend p),
    L.hyperbolicChangedNormTensorEquiv_apply D s i p,
    L.hyperbolicResidueProjection_off D s i hi,
    L.hyperbolicResidueProjection_off D s i hi w,
    L.changedResidualTensorEquiv_projection D i p]

/-- At the added scale, the induced action is the old action and fixes the
two coordinates of the residual plane. -/
theorem hyperbolicChangedResidual_action_at
    (p : NaiveOrthogonal.Point L.gram S) (z : T ⊗[κ] Vₘ s) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.hyperbolicResidualTensorEquivAt D s
        ((M).changedResidualTensorEquiv D s (extend p) z) =
      (L.changedResidualTensorEquiv D s p (L.hyperbolicResidualTensorEquivAt D s z).1,
        (L.hyperbolicResidualTensorEquivAt D s z).2) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨y, rfl⟩ := (M).residueTensorProjection_surjective D s z
  obtain ⟨w, rfl⟩ := (L.hyperbolicNormTensorEquiv D s s).surjective y
  rw [(M).changedResidualTensorEquiv_projection D s (extend p),
    L.hyperbolicChangedNormTensorEquiv_apply D s s p,
    L.hyperbolicResidueProjection_at D s,
    L.hyperbolicResidueProjection_at D s w,
    L.changedResidualTensorEquiv_projection D s p]

end LocalDensityMass.BasedLattice
