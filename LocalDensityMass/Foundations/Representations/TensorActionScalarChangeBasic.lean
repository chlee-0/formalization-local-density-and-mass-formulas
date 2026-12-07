import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import LocalDensityMass.Foundations.FlatDescent.ResidueTensorScalarTowerBasic

/-! Scalar change of tensor automorphisms and their whole projection and
quadratic laws. Receiving algebras need no smoothness, flatness or reducedness. -/
noncomputable section
open TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.TensorActionScalarChange
universe u
variable {A S T M N : Type u} [CommRing A] [CommRing S] [CommRing T]
  [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Genuine receiving-linear action through the literal tensor cancellation. -/
def action (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) : T ⊗[A] M ≃ₗ[T] T ⊗[A] M :=
  let c := AlgebraTensorModule.cancelBaseChange A S T T M
  c.symm ≪≫ₗ e.baseChange S T _ _ ≪≫ₗ c

/-- Cancellation retains every coefficient in a whole tensor. -/
theorem cancel_one (x : S ⊗[A] M) :
    AlgebraTensorModule.cancelBaseChange A S T T M (1 ⊗ₜ[S] x) =
      ScalarExtension.map (IsScalarTower.toAlgHom A S T) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul s x =>
    change (s • (1 : T)) ⊗ₜ[A] x = (algebraMap S T s) ⊗ₜ[A] x
    rw [Algebra.smul_def, mul_one]

/-- The whole old projection commutes with literal tensor cancellation. -/
theorem projection_cancel (f : M →ₗ[A] N) (x : T ⊗[S] (S ⊗[A] M)) :
    AlgebraTensorModule.cancelBaseChange A S T T N ((f.baseChange S).baseChange T x) =
      f.baseChange T (AlgebraTensorModule.cancelBaseChange A S T T M x) := by
  exact (congrArg (fun g : T ⊗[S] (S ⊗[A] M) →ₗ[T] T ⊗[A] N => g x)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange A S T f)).symm

/-- Every full projection square survives arbitrary receiving scalar change. -/
theorem action_projection (f : M →ₗ[A] N)
    (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M) (g : S ⊗[A] N ≃ₗ[S] S ⊗[A] N)
    (h : ∀ x, g (f.baseChange S x) = f.baseChange S (e x)) (x : T ⊗[A] M) :
    action (T := T) g (f.baseChange T x) = f.baseChange T (action (T := T) e x) := by
  let cM := AlgebraTensorModule.cancelBaseChange A S T T M
  let cN := AlgebraTensorModule.cancelBaseChange A S T T N
  have hb (w : T ⊗[S] (S ⊗[A] M)) :
      g.baseChange S T _ _ ((f.baseChange S).baseChange T w) =
        (f.baseChange S).baseChange T (e.baseChange S T _ _ w) := by
    induction w using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
    | add w z hw hz =>
      rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearMap.map_add, hw, hz]
    | tmul a w =>
      simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h]
  have hc : cN.symm (f.baseChange T x) = (f.baseChange S).baseChange T (cM.symm x) := by
    apply cN.injective
    rw [cN.apply_symm_apply, projection_cancel, cM.apply_symm_apply]
  change cN (g.baseChange S T _ _ (cN.symm (f.baseChange T x))) =
    f.baseChange T (cM (e.baseChange S T _ _ (cM.symm x)))
  rw [hc, hb, projection_cancel]

variable [Module.Free A M]

/-- Entire no-inverse-two quadratic scalar extension agrees across the tower. -/
theorem quadratic_cancel (q : QuadraticForm A M) :
    (ScalarExtension.quadratic (T := T) q).comp
      (AlgebraTensorModule.cancelBaseChange A S T T M).toLinearMap =
        ScalarExtension.quadratic (T := T) (ScalarExtension.quadratic (T := S) q) := by
  apply baseChange_ext
  intro x
  change ScalarExtension.quadratic q
    (AlgebraTensorModule.cancelBaseChange A S T T M (1 ⊗ₜ[S] x)) = _
  rw [cancel_one, ScalarExtension.quadratic_natural, ScalarExtension.quadratic_tmul]
  simp only [mul_one]
  rfl

/-- Source quadratic preservation survives every receiving algebra,
retaining the whole polynomial rather than just its polar form. -/
theorem action_quadratic (q : QuadraticForm A M)
    (e : S ⊗[A] M ≃ₗ[S] S ⊗[A] M)
    (h : ∀ x, ScalarExtension.quadratic (T := S) q (e x) = ScalarExtension.quadratic q x)
    (x : T ⊗[A] M) :
    ScalarExtension.quadratic (T := T) q (action e x) = ScalarExtension.quadratic q x := by
  let c := AlgebraTensorModule.cancelBaseChange A S T T M
  let qS := ScalarExtension.quadratic (T := S) q
  let qST := ScalarExtension.quadratic (T := T) qS
  have he : qST.comp (e.baseChange S T _ _).toLinearMap = qST := by
    apply baseChange_ext
    intro w
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.baseChange_tmul,
      qST, qS, ScalarExtension.quadratic_tmul, h]
  have hc (w : T ⊗[S] (S ⊗[A] M)) : ScalarExtension.quadratic q (c w) = qST w :=
    congrArg (fun Q : QuadraticForm T (T ⊗[S] (S ⊗[A] M)) => Q w) (quadratic_cancel q)
  change ScalarExtension.quadratic q (c (e.baseChange S T _ _ (c.symm x))) = _
  calc
    _ = qST (e.baseChange S T _ _ (c.symm x)) := hc _
    _ = qST (c.symm x) := congrArg (fun Q : QuadraticForm T _ => Q (c.symm x)) he
    _ = ScalarExtension.quadratic q (c (c.symm x)) := (hc _).symm
    _ = ScalarExtension.quadratic q x := congrArg (ScalarExtension.quadratic q) (c.apply_symm_apply x)

end LocalDensityMass.TensorActionScalarChange
