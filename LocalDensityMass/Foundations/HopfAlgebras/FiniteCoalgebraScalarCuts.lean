import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.TensorProduct.Finite

/-! Scalar extension of finite coalgebra embeddings and their
finite Artinian convolution duals. Splittings are linear, not coalgebra maps. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FiniteCoalgebraScalarCuts
universe u
variable {k C R : Type u} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup R] [Module k R] [Coalgebra k R]
  (S : Type u) [CommRing S] [Algebra k S]

/-- EXISTING scalar coalgebra map, with both entire coalgebra triangles. -/
def inclusion (j : C →ₗc[k] R) : S ⊗[k] C →ₗc[S] S ⊗[k] R :=
  Coalgebra.TensorProduct.map (CoalgHom.id S S) j

/-- Scalar triangle for every element, not just field-valued points. -/
theorem inclusion_apply (j : C →ₗc[k] R) (x : S ⊗[k] C) :
    inclusion S j x = TensorProduct.map (LinearMap.id : S →ₗ[k] S) j.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul s c => rfl

/-- Base-field linear splitting preserves scalar inclusion injection. -/
theorem inclusion_injective (j : C →ₗc[k] R) (hj : Function.Injective j) :
    Function.Injective (inclusion S j) := by
  let p := j.toLinearMap.leftInverse
  have hp (c : C) : p (j c) = c :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj) c
  have he : Function.LeftInverse (TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : S →ₗ[S] S) p) (inclusion S j) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul s c =>
      change s ⊗ₜ[k] p (j c) = s ⊗ₜ[k] c
      rw [hp]
  exact he.injective

/-- Only the finite cut is finite. The scalar algebra need not be. -/
theorem finite [Module.Finite k C] : Module.Finite S (S ⊗[k] C) := by
  infer_instance
end LocalDensityMass.FiniteCoalgebraScalarCuts

namespace LocalDensityMass.FiniteCoalgebraDual
open WithConv
universe u
variable {K : Type u} [Field K] (C : Type u) [AddCommGroup C] [Module K C]
  [Coalgebra K C] [Module.Finite K C]

/-- The same convolution algebra is a finite-dimensional module. -/
theorem finite : Module.Finite K (WithConv (C →ₗ[K] K)) :=
  Module.Finite.of_injective (WithConv.linearEquiv K (C →ₗ[K] K)).toLinearMap
    (WithConv.linearEquiv K (C →ₗ[K] K)).injective

/-- Finite dual is Artinian. No Artinian certificate is supplied. -/
theorem artinian : IsArtinianRing (WithConv (C →ₗ[K] K)) := by
  letI : Module.Finite K (WithConv (C →ₗ[K] K)) := finite (K := K) C
  exact IsArtinianRing.of_finite K _
end LocalDensityMass.FiniteCoalgebraDual
