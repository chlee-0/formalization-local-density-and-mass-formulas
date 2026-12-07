import LocalDensityMass.Foundations.Representations.TensorActionScalarChangeBasic

/-! Whole coefficient and group laws for tensor scalar-change actions.
No receiving flatness, smoothness or reducedness hypotheses. -/
noncomputable section
open TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.TensorActionScalarChange
universe u
variable {A S T U M : Type u} [CommRing A] [CommRing S] [CommRing T] [CommRing U]
  [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T]
  [Algebra A U] [Algebra S U] [IsScalarTower A S U]
  [AddCommGroup M] [Module A M]

omit [Algebra S T] [IsScalarTower A S T] [Algebra S U] [IsScalarTower A S U] in
/-- Entire coefficient composition on the tensor module. -/
theorem scalar_map_comp (φ : S →ₐ[A] T) (ψ : T →ₐ[A] U) (x : S ⊗[A] M) :
    ScalarExtension.map ψ (ScalarExtension.map φ x) = ScalarExtension.map (ψ.comp φ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => rfl

/-- Scalar change retains the whole source action on every old coefficient. -/
theorem action_map (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) (x : S ⊗[A] M) :
    action (T := T) e (ScalarExtension.map (IsScalarTower.toAlgHom A S T) x) =
      ScalarExtension.map (IsScalarTower.toAlgHom A S T) (e x) := by
  let c := AlgebraTensorModule.cancelBaseChange A S T T M
  have hc : c.symm (ScalarExtension.map (IsScalarTower.toAlgHom A S T) x) = 1 ⊗ₜ[S] x := by
    apply c.injective
    rw [c.apply_symm_apply, cancel_one]
  change c (e.baseChange S T _ _ (c.symm _)) = _
  rw [hc, LinearEquiv.baseChange_tmul, cancel_one]

/-- Every receiving pure tensor has its exact source action value. -/
theorem action_tmul (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) (a : T) (x : M) :
    action e (a ⊗ₜ[A] x) =
      a • ScalarExtension.map (IsScalarTower.toAlgHom A S T) (e (1 ⊗ₜ[A] x)) := by
  let c := AlgebraTensorModule.cancelBaseChange A S T T M
  change c (e.baseChange S T _ _ (a ⊗ₜ[S] (1 ⊗ₜ[A] x))) = _
  rw [LinearEquiv.baseChange_tmul]
  rw [show a ⊗ₜ[S] e (1 ⊗ₜ[A] x) = a • (1 ⊗ₜ[S] e (1 ⊗ₜ[A] x)) by
    simp only [smul_tmul', smul_eq_mul, mul_one]]
  rw [map_smul, cancel_one]

/-- S-coefficient maps give the entire receiving semilinear action law. -/
theorem action_natural (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) (φ : T →ₐ[S] U)
    (x : T ⊗[A] M) :
    ScalarExtension.map (φ.restrictScalars A) (action e x) =
      action (T := U) e (ScalarExtension.map (φ.restrictScalars A) x) := by
  have hf : (φ.restrictScalars A).comp (IsScalarTower.toAlgHom A S T) =
      IsScalarTower.toAlgHom A S U := by
    apply AlgHom.ext
    intro s
    exact φ.commutes s
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [action_tmul, ScalarExtension.map_smul, ScalarExtension.map_tmul, action_tmul,
      scalar_map_comp, hf]

/-- Genuine identity law on every receiving tensor. -/
theorem action_one : action (A := A) (S := S) (T := T)
    (1 : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) = 1 := by
  apply LinearEquiv.ext
  intro x
  simp only [action, LinearEquiv.trans_apply, LinearEquiv.baseChange_one]
  exact LinearEquiv.apply_symm_apply _ x

/-- Multiplication law, retaining receiving inverses. -/
theorem action_mul (e f : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) :
    action (T := T) (e*f) = action (T := T) e * action (T := T) f := by
  apply LinearEquiv.ext
  intro x
  simp only [action, LinearEquiv.trans_apply, LinearEquiv.baseChange_mul,
    LinearEquiv.mul_apply, LinearEquiv.symm_apply_apply]

/-- The literal scalar change of automorphisms is a true group hom. -/
def actionHom : (S ⊗[A] M ≃ₗ[S] S ⊗[A] M) →* (T ⊗[A] M ≃ₗ[T] T ⊗[A] M) where
  toFun := action
  map_one' := action_one
  map_mul' := action_mul

end LocalDensityMass.TensorActionScalarChange
