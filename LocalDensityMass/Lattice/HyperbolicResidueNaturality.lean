import LocalDensityMass.Lattice.HyperbolicResidueProjection

/-! Coefficient change for the canonical quotient splittings in Lemma H. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ T U : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)

/-- Away from the added scale the whole quotient comparison commutes with
coefficient change on the residue tensors. -/
theorem hyperbolicResidualTensorEquivOff_natural
    (φ : T →ₐ[κ] U) (i : ℕ) (hi : i ≠ s) (z : T ⊗[κ] Residual D M i) :
    ScalarExtension.map φ (L.hyperbolicResidualTensorEquivOff D s i hi z) =
      L.hyperbolicResidualTensorEquivOff D s i hi (ScalarExtension.map φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp only [hyperbolicResidualTensorEquivOff, LinearEquiv.baseChange_tmul,
      ScalarExtension.map_tmul]

/-- At the added scale apply the coefficient homomorphism to both plane coordinates. -/
theorem hyperbolicResidualTensorEquivAt_natural
    (φ : T →ₐ[κ] U) (z : T ⊗[κ] Residual D M s) :
    (ScalarExtension.map φ (L.hyperbolicResidualTensorEquivAt D s z).1,
      fun j => φ ((L.hyperbolicResidualTensorEquivAt D s z).2 j)) =
      L.hyperbolicResidualTensorEquivAt D s (ScalarExtension.map φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;> rfl
  | add x y hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [← hx, ← hy] <;> rfl
  | tmul a x =>
    simp only [hyperbolicResidualTensorEquivAt, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, ScalarExtension.map_tmul]
    refine Prod.ext rfl ?_
    funext j
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]

end LocalDensityMass.BasedLattice
