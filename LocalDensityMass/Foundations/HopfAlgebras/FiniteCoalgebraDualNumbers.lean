import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Milne12.18: both coefficients of a map from the convolution
dual to the dual numbers are recovered by finite bidual evaluation.
No group-like,skew primitive,duality or quotient certificate is supplied. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FiniteCoalgebraDualNumbers
open WithConv
universe u
variable {k : Type u} [Field k] (C : Type u) [AddCommGroup C] [Module k C]
  [Coalgebra k C] [Module.Finite k C]

/-- The EXISTING convolution algebra, not composition or pointwise product. -/
abbrev DualAlgebra := WithConv (C →ₗ[k] k)

def pairing (φ ψ : C →ₗ[k] k) : C ⊗[k] C →ₗ[k] k :=
  (LinearMap.mul' k k).comp (TensorProduct.map φ ψ)

@[simp] theorem pairing_tmul (φ ψ : C →ₗ[k] k) (x y : C) :
    pairing C φ ψ (x ⊗ₜ[k] y) = φ x * ψ y := by simp [pairing]

theorem pairing_slice (φ ψ : C →ₗ[k] k) (z : C ⊗[k] C) :
    φ (FiniteCoordinateSubcomodule.slice ψ z) = pairing C φ ψ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [mul_comm]

/-- All dual pairings reflect the entire tensor equation. -/
theorem tensor_eq_of_pairings (x y : C ⊗[k] C)
    (h : ∀ φ ψ : C →ₗ[k] k, pairing C φ ψ x = pairing C φ ψ y) : x = y := by
  apply sub_eq_zero.mp
  apply AffineGroupCenter.tensor_eq_zero_of_slices
  intro ψ
  apply (Module.evalEquiv k C).injective
  apply LinearMap.ext
  intro φ
  change φ (FiniteCoordinateSubcomodule.slice ψ (x-y)) = φ 0
  rw [pairing_slice,map_sub,h φ ψ,sub_self,map_zero]

variable (f : DualAlgebra (k := k) C →ₐ[k] TrivSqZeroExt k k)

/-- Scalar coordinate of f,constructed using finite bidual evaluation. -/
def scalarCoordinate : C := (Module.evalEquiv k C).symm
  (((TrivSqZeroExt.fstHom k k k).comp f).toLinearMap.comp
    (WithConv.linearEquiv k (C →ₗ[k] k)).symm.toLinearMap)

/-- Infinitesimal coordinate of f, with all nilpotent information retained. -/
def infinitesimalCoordinate : C := (Module.evalEquiv k C).symm
  ((TrivSqZeroExt.sndHom k k).comp (f.toLinearMap.comp
    (WithConv.linearEquiv k (C →ₗ[k] k)).symm.toLinearMap))

theorem scalar_evaluate (φ : C →ₗ[k] k) :
    φ (scalarCoordinate C f) = (f (toConv φ)).fst := by
  exact Module.apply_evalEquiv_symm_apply k C φ _

theorem infinitesimal_evaluate (φ : C →ₗ[k] k) :
    φ (infinitesimalCoordinate C f) = (f (toConv φ)).snd := by
  exact Module.apply_evalEquiv_symm_apply k C φ _

/-- Entire scalar coproduct follows from the multiplicative map f. -/
theorem scalar_comul : Coalgebra.comul (R := k) (scalarCoordinate C f) =
    scalarCoordinate C f ⊗ₜ[k] scalarCoordinate C f := by
  apply tensor_eq_of_pairings
  intro φ ψ
  calc
    pairing C φ ψ (Coalgebra.comul (scalarCoordinate C f)) =
        (toConv φ * toConv ψ : DualAlgebra (k := k) C) (scalarCoordinate C f) := rfl
    _ = (f (toConv φ * toConv ψ)).fst := by
      simpa only [toConv_ofConv] using scalar_evaluate C f
        (toConv φ * toConv ψ : DualAlgebra (k := k) C).ofConv
    _ = (f (toConv φ)).fst * (f (toConv ψ)).fst := by rw [map_mul,TrivSqZeroExt.fst_mul]
    _ = pairing C φ ψ (scalarCoordinate C f ⊗ₜ[k] scalarCoordinate C f) := by
      rw [pairing_tmul,scalar_evaluate,scalar_evaluate]

/-- Unitality gives epsilon(a)=1. -/
theorem scalar_counit : Coalgebra.counit (R := k) (scalarCoordinate C f) = 1 := by
  have h := scalar_evaluate C f (Coalgebra.counit (R := k))
  change Coalgebra.counit (scalarCoordinate C f) = (f 1).fst at h
  simpa only [map_one,TrivSqZeroExt.fst_one] using h

/-- Multiplication of dual numbers gives the whole skew coproduct. -/
theorem infinitesimal_comul : Coalgebra.comul (R := k) (infinitesimalCoordinate C f) =
    scalarCoordinate C f ⊗ₜ[k] infinitesimalCoordinate C f +
      infinitesimalCoordinate C f ⊗ₜ[k] scalarCoordinate C f := by
  apply tensor_eq_of_pairings
  intro φ ψ
  calc
    pairing C φ ψ (Coalgebra.comul (infinitesimalCoordinate C f)) =
        (toConv φ * toConv ψ : DualAlgebra (k := k) C) (infinitesimalCoordinate C f) := rfl
    _ = (f (toConv φ * toConv ψ)).snd := by
      simpa only [toConv_ofConv] using infinitesimal_evaluate C f
        (toConv φ * toConv ψ : DualAlgebra (k := k) C).ofConv
    _ = (f (toConv φ)).fst * (f (toConv ψ)).snd +
        (f (toConv φ)).snd * (f (toConv ψ)).fst := by rw [map_mul]; rfl
    _ = pairing C φ ψ (scalarCoordinate C f ⊗ₜ[k] infinitesimalCoordinate C f +
        infinitesimalCoordinate C f ⊗ₜ[k] scalarCoordinate C f) := by
      rw [map_add,pairing_tmul,pairing_tmul,scalar_evaluate,scalar_evaluate,
        infinitesimal_evaluate,infinitesimal_evaluate]

theorem infinitesimal_counit : Coalgebra.counit (R := k) (infinitesimalCoordinate C f) = 0 := by
  have h := infinitesimal_evaluate C f (Coalgebra.counit (R := k))
  change Coalgebra.counit (infinitesimalCoordinate C f) = (f 1).snd at h
  simpa only [map_one,TrivSqZeroExt.snd_one] using h

/-- Surjectivity reaches the nonzero epsilon coordinate, not only points. -/
theorem infinitesimal_ne_zero (hf : Function.Surjective f) : infinitesimalCoordinate C f ≠ 0 := by
  intro hz
  obtain ⟨φ,hφ⟩ := hf (TrivSqZeroExt.inr (1 : k))
  have h := infinitesimal_evaluate C f φ.ofConv
  rw [hz,map_zero,toConv_ofConv,hφ,TrivSqZeroExt.snd_inr] at h
  exact zero_ne_one h

variable {R : Type u} [AddCommGroup R] [Module k R] [Coalgebra k R]

/-- Every finite subcoalgebra embedding transfers the obstruction on the same elements. -/
theorem not_surjective_of_skew_zero (j : C →ₗc[k] R) (hj : Function.Injective j)
    (hS : ∀ a b : R, Coalgebra.comul (R := k) a = a ⊗ₜ[k] a →
      Coalgebra.counit (R := k) a = 1 →
      Coalgebra.comul (R := k) b = a ⊗ₜ[k] b + b ⊗ₜ[k] a → b = 0) :
    ¬ Function.Surjective f := by
  intro hf
  let a := scalarCoordinate C f
  let b := infinitesimalCoordinate C f
  have ha : Coalgebra.comul (R := k) (j a) = j a ⊗ₜ[k] j a := by
    rw [← CoalgHomClass.map_comp_comul_apply j,scalar_comul]
    rfl
  have hε : Coalgebra.counit (R := k) (j a) = 1 := by
    rw [CoalgHomClass.counit_comp_apply j,scalar_counit]
  have hb : Coalgebra.comul (R := k) (j b) = j a ⊗ₜ[k] j b + j b ⊗ₜ[k] j a := by
    rw [← CoalgHomClass.map_comp_comul_apply j,infinitesimal_comul,map_add]
    rfl
  have h := hS (j a) (j b) ha hε hb
  exact infinitesimal_ne_zero C f hf (hj (h.trans (map_zero j).symm))

end LocalDensityMass.FiniteCoalgebraDualNumbers
