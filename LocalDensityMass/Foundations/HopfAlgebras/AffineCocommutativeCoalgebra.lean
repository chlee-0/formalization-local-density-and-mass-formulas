import LocalDensityMass.Foundations.HopfAlgebras.AffineFiniteCoalgebra
import Mathlib.RingTheory.Coalgebra.Convolution

/-! Affine group commutativity gives the whole coproduct flip
law and cocommutativity on finite LINEAR cuts. No reducedness or FT. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.CoalgebraSubspaceRestriction
variable {k R : Type u} [Field k] [AddCommGroup R] [Module k R] [Coalgebra k R]
  [Coalgebra.IsCocomm k R] (V : Submodule k R)
  (hV : ∀ x : V, Coalgebra.comul (R := k) x.val ∈ LinearMap.range (square V))

/-- The same both-factor inclusion commutes with the entire tensor flip. -/
theorem square_comm (z : V ⊗[k] V) :
    square V (TensorProduct.comm k V V z) = TensorProduct.comm k R R (square V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => rfl

/-- Tensor injection reflects the whole cocommutativity law. -/
def cocommutative : letI := coalgebra V hV; Coalgebra.IsCocomm k V := by
  letI := coalgebra V hV
  refine ⟨?_⟩
  ext x
  apply square_injective V
  change square V (TensorProduct.comm k V V (comul V x)) = square V (comul V x)
  rw [square_comm,comul_spec V hV,Coalgebra.comm_comul]
end LocalDensityMass.CoalgebraSubspaceRestriction

namespace LocalDensityMass.AffineCocommutativeCoalgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
variable (hcomm : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
  (p q : X ⟶ affine (A := k) R), p*q = q*p)
include hcomm

/-- All-scheme multiplication commutativity retains entire affine coordinates. -/
theorem coordinate_product_comm {T : Type u} [CommRing T] [Algebra k T]
    (f g : R →ₐ[k] T) :
    ComponentAlgebra.pointMul (comultiplication (A := k) R) f g =
      ComponentAlgebra.pointMul (comultiplication (A := k) R) g f := by
  have h := congrArg (coordinates R)
    (hcomm (affine (A := k) T) (affineMap f) (affineMap g))
  have hp (a b : R →ₐ[k] T) :
      Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.productMap a b := by ext x <;> simp
  simpa only [coordinates_mul,coordinates_affineMap,hp,ComponentAlgebra.pointMul] using h

/-- Both universal tensor points recover the full coproduct flip equation. -/
theorem coordinate_cocommutativity :
    (Algebra.TensorProduct.comm k R R).toAlgHom.comp (comultiplication (A := k) R) =
      comultiplication (A := k) R := by
  have h := coordinate_product_comm R hcomm
    (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)
    (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R)
  have hL : Algebra.TensorProduct.productMap (R := k)
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R)
      (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R) = AlgHom.id k _ := by
    ext x y <;> simp
  have hR : Algebra.TensorProduct.productMap (R := k)
      (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R)
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] R) =
      (Algebra.TensorProduct.comm k R R).toAlgHom := by ext x y <;> simp
  simpa only [ComponentAlgebra.pointMul,hL,hR,AlgHom.id_comp] using h.symm

/-- No receiving Field/Reduced/Flat assumption is needed for the whole flip law. -/
theorem coordinate_cocommutativity_apply (r : R) :
    TensorProduct.comm k R R (comultiplication (A := k) R r) =
      comultiplication (A := k) R r :=
  AlgHom.congr_fun (coordinate_cocommutativity R hcomm) r

/-- The same Hopf coproduct is cocommutative. -/
def coordinateAlgebra (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) R), p*q = q*p) :
    letI b := AffineHopf.bialgebra (k := k) R
    letI : Module k R := b.toAlgebra.toModule
    letI : Coalgebra k R := b.toCoalgebra
    Coalgebra.IsCocomm k R := by
  letI b := AffineHopf.bialgebra (k := k) R
  letI : Module k R := b.toAlgebra.toModule
  letI : Coalgebra k R := b.toCoalgebra
  exact ⟨by ext r; exact coordinate_cocommutativity_apply R h r⟩

end LocalDensityMass.AffineCocommutativeCoalgebra

namespace LocalDensityMass.AffineCocommutativeCoalgebra
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
variable (hcomm : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
  (p q : X ⟶ affine (A := k) R), p*q = q*p)
include hcomm

/-- Finite cut inherits cocommutativity through its whole inclusion. -/
def cut (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) R), p*q = q*p) (s : Finset R) :
    letI := AffineFiniteCoalgebra.coalgebra (k := k) R s
    Coalgebra.IsCocomm k (AffineFiniteCoalgebra.space (k := k) R s) := by
  letI : Coalgebra k R := AffineFiniteCoalgebra.ambient (k := k) R
  letI : Coalgebra.IsCocomm k R := coordinateAlgebra R h
  exact CoalgebraSubspaceRestriction.cocommutative
    (AffineFiniteCoalgebra.space (k := k) R s) (AffineFiniteCoalgebra.stable R s)

/-- Cut supplies Mathlib's commutative convolution ring. -/
def cutDualCommRing (h : ∀ (X : Over (NaiveOrthogonal.Base (A := k)))
    (p q : X ⟶ affine (A := k) R), p*q = q*p) (s : Finset R) :
    letI := AffineFiniteCoalgebra.coalgebra (k := k) R s
    CommRing (WithConv (AffineFiniteCoalgebra.space (k := k) R s →ₗ[k] k)) := by
  letI := AffineFiniteCoalgebra.coalgebra (k := k) R s
  letI := cut R h s
  infer_instance

/-- EXISTING convolution multiplication on the same dual is commutative. -/
theorem cut_dual_mul_comm (s : Finset R) :
    letI := AffineFiniteCoalgebra.coalgebra (k := k) R s
    ∀ f g : WithConv (AffineFiniteCoalgebra.space (k := k) R s →ₗ[k] k), f*g = g*f := by
  letI := AffineFiniteCoalgebra.coalgebra (k := k) R s
  letI := cut R hcomm s
  intro f g
  exact mul_comm f g
end LocalDensityMass.AffineCocommutativeCoalgebra
