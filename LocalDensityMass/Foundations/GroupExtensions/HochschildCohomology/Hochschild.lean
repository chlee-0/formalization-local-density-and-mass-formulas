import Mathlib.RingTheory.Bialgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# The low-degree Hochschild cobar maps

Conrad, *Reductive group schemes*, Appendix B.2, p. 284. For a right comodule
with coaction `ρ : V →ₗ[A] V ⊗[A] B`, the cochains are left-associated tensor
products. The signed faces are the coaction, the comultiplications in order,
and insertion of the last unit. The antipode does not enter these maps.

The coaction is `TauCeti.Comodule.coact`.
-/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.Hochschild

universe u v w

variable (A : Type u) (B : Type v) (V : Type w)
variable [CommRing A] [CommRing B] [Bialgebra A B]
variable [AddCommGroup V] [Module A V]

abbrev C0 := V
abbrev C1 := V ⊗[A] B
abbrev C2 := C1 A B V ⊗[A] B
abbrev C3 := C2 A B V ⊗[A] B

/-- The last coface, appending the unit in the next tensor factor. -/
def appendUnit : V →ₗ[A] C1 A B V :=
  (TensorProduct.mk A V B).flip 1

@[simp] theorem appendUnit_apply (x : V) : appendUnit A B V x = x ⊗ₜ[A] (1 : B) :=
  rfl

/-- The internal coface applying comultiplication to the last factor. -/
def splitLast : C1 A B V →ₗ[A] C2 A B V :=
  (TensorProduct.assoc A V B B).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := A) (A := B)).lTensor V

/-- A normalized left integral satisfies λ(1) = 1 and
`(id ⊗ λ) Δ(b) = λ(b) • 1` under the right tensor unitor. -/
structure NormalizedLeftIntegral where
  toLinearMap : B →ₗ[A] A
  map_one : toLinearMap 1 = 1
  leftInvariant : ∀ b : B,
    LinearMap.tensorComponent toLinearMap (Coalgebra.comul (R := A) b) =
      toLinearMap b • (1 : B)

variable {A B V} [Comodule A B V]

/-- `d⁰(v) = ρ(v) - v ⊗ 1`. -/
def d0 : C0 V →ₗ[A] C1 A B V :=
  Comodule.coact (R := A) (C := B) (M := V) - appendUnit A B V

/-- `d¹(v ⊗ b) = ρ(v) ⊗ b - v ⊗ Δ(b) + (v ⊗ b) ⊗ 1`. -/
def d1 : C1 A B V →ₗ[A] C2 A B V :=
  (Comodule.coact (R := A) (C := B) (M := V)).rTensor B -
    splitLast A B V + appendUnit A B (C1 A B V)

/-- `d²(v ⊗ b ⊗ c) = ρ(v) ⊗ b ⊗ c - v ⊗ Δ(b) ⊗ c
+ v ⊗ b ⊗ Δ(c) - v ⊗ b ⊗ c ⊗ 1`. -/
def d2 : C2 A B V →ₗ[A] C3 A B V := by
  let firstTwo : C1 A B V →ₗ[A] C2 A B V :=
    (Comodule.coact (R := A) (C := B) (M := V)).rTensor B - splitLast A B V
  let extended : C2 A B V →ₗ[A] C3 A B V := firstTwo.rTensor B
  let split : C2 A B V →ₗ[A] C3 A B V := splitLast A B (C1 A B V)
  let unit : C2 A B V →ₗ[A] C3 A B V := appendUnit A B (C2 A B V)
  letI cochainsOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI cochainsTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI cochainsThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  letI cochainMapSub : Sub (C2 A B V →ₗ[A] C3 A B V) := inferInstance
  exact ((extended + split) - unit : C2 A B V →ₗ[A] C3 A B V)

end LocalDensityMass.Foundations.ConradB35.Hochschild
