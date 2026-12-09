import LocalDensityMass.Geometry.Components.ComponentSchemes.FiniteFunctionComponentGroupCore

/-! Commutativity of a constant group scheme follows from whole tensor
coefficients; it applies on arbitrary nonreduced and nonaffine tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.FiniteFunctionGroup
attribute [local instance] Over.cartesianMonoidalCategory
variable {k C : Type u} [Field k] [CommGroup C] [Fintype C] [DecidableEq C]
local instance commutativeFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := k) (C → k)) := schemeGroup

omit [CommGroup C] in
theorem pair_comm (w : (C → k) ⊗[k] (C → k)) (c d : C) :
    pairEquiv (k := k) (C := C) ((Algebra.TensorProduct.comm k (C → k) (C → k)) w) (c,d) =
      pairEquiv (k := k) (C := C) w (d,c) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero,Pi.zero_apply]
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul f g => rw [Algebra.TensorProduct.comm_tmul,mixedEquiv_tmul,mixedEquiv_tmul,mul_comm]

theorem comultiplication_comm (h : C → k) :
    (Algebra.TensorProduct.comm k (C → k) (C → k)) ((comultiplication (k := k) (C := C)) h) = (comultiplication (k := k) (C := C)) h := by
  apply (pairEquiv (k := k) (C := C)).injective
  funext p
  rcases p with ⟨c,d⟩
  rw [pair_comm,comultiplication_coefficient,comultiplication_coefficient,mul_comm]

variable {T : Type u} [CommRing T] [Algebra k T]
omit [CommGroup C] [Fintype C] [DecidableEq C] in
theorem productMap_comm (f g : (C → k) →ₐ[k] T) (w : (C → k) ⊗[k] (C → k)) :
    Algebra.TensorProduct.productMap f g w = Algebra.TensorProduct.productMap g f
      ((Algebra.TensorProduct.comm k (C → k) (C → k)) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b => rw [Algebra.TensorProduct.comm_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,mul_comm]

theorem algebraPoints_comm (f g : (C → k) →ₐ[k] T) :
    letI := algebraPointsGroup (k := k) (C := C) T
    f*g=g*f := by
  letI := algebraPointsGroup (k := k) (C := C) T
  apply AlgHom.ext
  intro h
  change Algebra.TensorProduct.productMap f g ((comultiplication (k := k) (C := C)) h) =
    Algebra.TensorProduct.productMap g f ((comultiplication (k := k) (C := C)) h)
  rw [productMap_comm,comultiplication_comm]

theorem schemePoints_comm (X : Over (NaiveOrthogonal.Base (A := k)))
    (f g : X ⟶ AffineEtaleReduction.affine (A := k) (C → k)) : f*g=g*f := by
  letI := algebraPointsGroup (k := k) (C := C) (NaiveOrthogonal.globalRing X)
  apply (schemePoints (k := k) (C := C) X).injective
  rw [map_mul,map_mul]
  exact algebraPoints_comm _ _

theorem scheme_isCommMonObj : IsCommMonObj (AffineEtaleReduction.affine (A := k) (C → k)) :=
  (isCommMonObj_iff_isMulCommutative _).mpr (fun X => ⟨⟨schemePoints_comm X⟩⟩)
end LocalDensityMass.FiniteFunctionGroup
