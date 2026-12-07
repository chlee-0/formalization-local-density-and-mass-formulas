import Mathlib.RingTheory.Bialgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-! The low-degree cobar convention of Conrad, Appendix B.2. -/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.HochschildDescent

section Faces

variable (A B V : Type*) [CommRing A] [CommRing B] [Bialgebra A B]
  [AddCommMonoid V] [Module A V]

abbrev C1 := V ⊗[A] B
abbrev C2 := C1 A B V ⊗[A] B
abbrev C3 := C2 A B V ⊗[A] B

/-- The last coface sends a cochain `x` to `x ⊗ 1`. -/
def appendUnit : V →ₗ[A] C1 A B V :=
  (TensorProduct.mk A V B).flip 1

/-- Apply comultiplication to the last factor, with left-associated tensors. -/
def splitLast : C1 A B V →ₗ[A] C2 A B V :=
  (TensorProduct.assoc A V B B).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := A) (A := B)).lTensor V

theorem splitLast_tmul (v : V) (b : B) :
    splitLast A B V (v ⊗ₜ[A] b) =
      ((TensorProduct.mk A V B) v).rTensor B (Coalgebra.comul (R := A) b) := by
  have h : (TensorProduct.assoc A V B B).symm.toLinearMap ∘ₗ
      (TensorProduct.mk A V (B ⊗[A] B)) v = ((TensorProduct.mk A V B) v).rTensor B :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h (Coalgebra.comul (R := A) b)

end Faces

variable {A B V : Type*} [CommRing A] [CommRing B] [Bialgebra A B]
  [AddCommGroup V] [Module A V] [Comodule A B V]

/-- `d⁰(v) = ρ(v) - v ⊗ 1`. -/
def d0 : V →ₗ[A] C1 A B V :=
  Comodule.coact - appendUnit A B V

/-- `d¹(v ⊗ b) = ρ(v) ⊗ b - v ⊗ Δ(b) + v ⊗ b ⊗ 1`. -/
def d1 : C1 A B V →ₗ[A] C2 A B V :=
  (Comodule.coact (R := A) (C := B) (M := V)).rTensor B -
    splitLast A B V + appendUnit A B (C1 A B V)

/-- `d²(v ⊗ b ⊗ c) = ρ(v) ⊗ b ⊗ c - v ⊗ Δ(b) ⊗ c
    + v ⊗ b ⊗ Δ(c) - v ⊗ b ⊗ c ⊗ 1`. -/
def d2 : C2 A B V →ₗ[A] C3 A B V := by
  let first : C1 A B V →ₗ[A] C2 A B V :=
    (Comodule.coact (R := A) (C := B) (M := V)).rTensor B - splitLast A B V
  let extended : C2 A B V →ₗ[A] C3 A B V := first.rTensor B
  let split : C2 A B V →ₗ[A] C3 A B V := splitLast A B (C1 A B V)
  let unit : C2 A B V →ₗ[A] C3 A B V := appendUnit A B (C2 A B V)
  letI cochainsOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI cochainsTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI cochainsThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  exact (Sub.sub (extended + split) unit : C2 A B V →ₗ[A] C3 A B V)

end LocalDensityMass.Foundations.ConradB35.HochschildDescent
