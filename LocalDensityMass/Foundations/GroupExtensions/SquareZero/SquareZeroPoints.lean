import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import Mathlib.RingTheory.TensorProduct.Maps

/-! Affine points for Conrad B.2.5. A point of `Spec R` over `C` is the algebra map
`R →ₐ[A] C` with Mathlib's convolution group law. All tests below are affine,
and the universal pair over `B ⊗[A] B` detects the comultiplication identity. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R B C D : Type*} [CommRing A]
  [CommRing R] [HopfAlgebra A R] [CommRing B] [HopfAlgebra A B]
  [CommRing C] [Algebra A C] [CommRing D] [Algebra A D]

/-- Convolution points of the commutative Hopf algebra `R`. -/
abbrev Points (A R C : Type*) [CommRing A] [CommRing R] [HopfAlgebra A R]
    [CommRing C] [Algebra A C] := WithConv (R →ₐ[A] C)

/-- Evaluate a scheme map with coordinates `f` on a point of its domain. -/
def eval (f : Points A R B) (h : Points A B C) : Points A R C :=
  AlgHom.mapValue h.ofConv f

@[simp] theorem eval_mul (f g : Points A R B) (h : Points A B C) :
    eval (f * g) h = eval f h * eval g h :=
  (AlgHom.mapValue h.ofConv).map_mul _ _

@[simp] theorem eval_inv (f : Points A R B) (h : Points A B C) :
    eval f⁻¹ h = (eval f h)⁻¹ := by
  change AlgHom.mapValue (H := R) h.ofConv f⁻¹ =
    (AlgHom.mapValue (H := R) h.ofConv f)⁻¹
  exact (AlgHom.mapValue (H := R) h.ofConv).map_inv f

@[simp] theorem eval_one (h : Points A B C) : eval (1 : Points A R B) h = 1 :=
  (AlgHom.mapValue h.ofConv).map_one

/-- The tensor-product point with coordinates given by a pair of points. -/
def pair (h k : Points A B C) : (B ⊗[A] B) →ₐ[A] C :=
  Algebra.TensorProduct.lift h.ofConv k.ofConv (fun _ _ => Commute.all _ _)

/-- The universal first point of the group on its square. -/
def first : Points A B (B ⊗[A] B) := toConv Algebra.TensorProduct.includeLeft

/-- The universal second point of the group on its square. -/
def second : Points A B (B ⊗[A] B) := toConv Algebra.TensorProduct.includeRight

@[simp] theorem pair_first : pair (first (A := A) (B := B)) second = AlgHom.id A _ := by
  exact Algebra.TensorProduct.lift_includeLeft_includeRight

@[simp] theorem eval_identity (f : Points A R B) : eval f (toConv (AlgHom.id A B)) = f := by
  apply ofConv_injective
  ext x
  rfl

/-- A map multiplicative at every pair of affine points preserves comultiplication. -/
theorem comul_of_eval_mul (f : Points A R B)
    (hf : eval f (first (A := A) * second) = eval f first * eval f second) :
    (Algebra.TensorProduct.map f.ofConv f.ofConv).comp (Bialgebra.comulAlgHom A R) =
      (Bialgebra.comulAlgHom A B).comp f.ofConv := by
  have hpair : pair (eval f first) (eval f second) =
      Algebra.TensorProduct.map f.ofConv f.ofConv := by
    apply Algebra.TensorProduct.ext'
    intro r s
    simp [pair, eval, first, second, Algebra.TensorProduct.tmul_mul_tmul]
  apply AlgHom.ext
  intro r
  change _ = _
  have h := congrArg (fun q : Points A R (B ⊗[A] B) => q.ofConv r) hf
  change (first * second : Points A B (B ⊗[A] B)).ofConv (f.ofConv r) =
    (eval f first * eval f second).ofConv r at h
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply] at h
  change pair first second (Coalgebra.comul (R := A) (f.ofConv r)) =
    pair (eval f first) (eval f second) (Coalgebra.comul (R := A) r) at h
  rw [pair_first, hpair] at h
  exact h.symm

/-- A group-valued multiplicative scheme map gives the bialgebra map
(and hence the homomorphism of the affine groups). -/
def bialgHomOfMultiplicative (f : Points A R B)
    (hunit : eval f (1 : Points A B A) = 1)
    (hmul : eval f (first (A := A) * second) = eval f first * eval f second) :
    R →ₐc[A] B :=
  BialgHom.ofAlgHom f.ofConv
    (by
      have h : (Bialgebra.counitAlgHom A B).comp f.ofConv =
          (Algebra.ofId A A).comp (Bialgebra.counitAlgHom A R) := congrArg ofConv hunit
      simpa using h)
    (comul_of_eval_mul f hmul)

@[simp] theorem bialgHomOfMultiplicative_toAlgHom (f : Points A R B) (hunit) (hmul) :
    (bialgHomOfMultiplicative f hunit hmul).toAlgHom = f.ofConv := rfl

/-- The bialgebra map preserves pointwise convolution in every affine test. -/
theorem eval_bialgHom_mul (f : R →ₐc[A] B) (h k : Points A B C) :
    eval (toConv f.toAlgHom) (h * k) =
      eval (toConv f.toAlgHom) h * eval (toConv f.toAlgHom) k :=
  (BialgHom.mapDomain (A := C) f).map_mul h k

end
end LocalDensityMass.Foundations.ConradB35
