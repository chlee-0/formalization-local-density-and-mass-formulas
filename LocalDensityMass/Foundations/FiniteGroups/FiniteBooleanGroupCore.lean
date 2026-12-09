import LocalDensityMass.Geometry.Components.ReflectionAndDickson.BinaryReflectionSection
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-! A finite commutative group of exponent two has a finite binary
basis. Cardinality and generator bounds include the trivial group. -/
noncomputable section
open scoped BigOperators
universe u v
namespace LocalDensityMass.FiniteBooleanGroup
variable {C : Type u} [CommGroup C] [Finite C] (h2 : ∀ c : C, c*c=1)

def module : Module (ZMod 2) (Additive C) :=
  AddCommGroup.zmodModule (fun c => by
    change (2 : ℕ) • c = 0
    have h := congrArg Additive.ofMul (h2 c.toMul)
    simpa only [two_nsmul, _root_.ofMul_mul, _root_.ofMul_toMul, _root_.ofMul_one] using h)
variable [Module (ZMod 2) (Additive C)]
local instance booleanFiniteDimensional : Module.Finite (ZMod 2) (Additive C) := Module.Finite.of_finite

def beta : ℕ := Module.finrank (ZMod 2) (Additive C)

def coordinates : C ≃* ULift.{u} (Fin (beta (C := C)) → Multiplicative (ZMod 2)) where
  toFun c := ULift.up (fun i => Multiplicative.ofAdd ((Module.finBasis (ZMod 2) (Additive C)).equivFun (Additive.ofMul c) i))
  invFun b := Additive.toMul ((Module.finBasis (ZMod 2) (Additive C)).equivFun.symm (fun i => (b.down i).toAdd))
  left_inv c := by
    change (Module.finBasis (ZMod 2) (Additive C)).equivFun.symm
      ((Module.finBasis (ZMod 2) (Additive C)).equivFun (Additive.ofMul c)) = Additive.ofMul c
    exact LinearEquiv.symm_apply_apply _ _
  right_inv b := by
    apply ULift.ext
    change (fun i => Multiplicative.ofAdd ((Module.finBasis (ZMod 2) (Additive C)).equivFun
      ((Module.finBasis (ZMod 2) (Additive C)).equivFun.symm (fun i => (b.down i).toAdd)) i)) = b.down
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_mul' c d := by
    apply ULift.ext
    funext i
    exact congrArg Multiplicative.ofAdd (congrFun
      ((Module.finBasis (ZMod 2) (Additive C)).equivFun.map_add (Additive.ofMul c) (Additive.ofMul d)) i)

theorem card : Nat.card C = 2 ^ beta (C := C) := by
  have h := Nat.card_congr (coordinates (C := C)).toEquiv
  rw [Nat.card_ulift,Nat.card_fun] at h
  have htwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  rw [htwo,Nat.card_fin] at h
  exact h

variable {I : Type v} [Fintype I] [DecidableEq I] (c : I → C)

omit [Finite C] [Module (ZMod 2) (Additive C)] in
theorem product_surjective (hgen : Subgroup.closure (Set.range c) = ⊤) :
    Function.Surjective (BinaryReflection.productHom c (fun i => h2 (c i))) := by
  have hle : Subgroup.closure (Set.range c) ≤ (BinaryReflection.productHom c (fun i => h2 (c i))).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨BinaryReflection.basis i,BinaryReflection.productHom_basis _ _ i⟩
  intro x
  exact hle (hgen ▸ Subgroup.mem_top x)

include h2 in
theorem beta_le (hgen : Subgroup.closure (Set.range c) = ⊤) : beta (C := C) ≤ Fintype.card I := by
  have h := Nat.card_le_card_of_surjective _ (product_surjective h2 c hgen)
  rw [card (C := C)] at h
  have hh : Nat.card (ULift.{u} (I → Multiplicative (ZMod 2))) = 2 ^ Fintype.card I := by
    rw [Nat.card_ulift,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card,Nat.card_eq_fintype_card]
  rw [hh] at h
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp h
end LocalDensityMass.FiniteBooleanGroup
