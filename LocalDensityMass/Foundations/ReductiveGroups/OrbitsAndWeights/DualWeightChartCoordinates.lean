import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Basic

/-! # Left semi-invariant chart coordinates from a dual weight

A covector of the dual representation that has a weight for a whole Hopf
quotient makes the corresponding matrix coefficient a left semi-invariant.
The character is inverted by the antipode. Its value is a unit over every
value algebra, so left multiplication preserves the chart's unit condition.
-/

noncomputable section

open TauCeti WithConv
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightChartCoordinates

private theorem left_tensor_of_right_antipode
    {R H Q : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup Q]
    [Module R H] [Module R Q]
    (q : H →ₗ[R] Q) (s : H →ₗ[R] H) (t : Q →ₗ[R] Q)
    (hq : ∀ x, q (s x) = t (q x)) (hs : ∀ x, s (s x) = x)
    (z : H ⊗[R] H) (c : H) (u : Q)
    (hright : TensorProduct.map LinearMap.id q
        (TensorProduct.map s s (TensorProduct.comm R H H z)) = s c ⊗ₜ[R] u) :
    TensorProduct.map q LinearMap.id z = t u ⊗ₜ[R] c := by
  have hmap : TensorProduct.map t s ∘ₗ (TensorProduct.comm R H Q).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id q ∘ₗ TensorProduct.map s s ∘ₗ
        (TensorProduct.comm R H H).toLinearMap = TensorProduct.map q LinearMap.id := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, ← hq, hs]
  have he := LinearMap.congr_fun hmap z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at he
  rw [hright, TensorProduct.comm_tmul, TensorProduct.map_tmul, hs] at he
  exact he.symm

private theorem left_convolution_apply_of_comul
    {R H Q A : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
    [CommRing Q] [Algebra R Q] [CommSemiring A] [Algebra R A]
    (q : H →ₐ[R] Q) (h : Q →ₐ[R] A) (g : H →ₐ[R] A) (c : H) (u : Q)
    (hc : TensorProduct.map q.toLinearMap LinearMap.id
      (Coalgebra.comul (R := R) c) = u ⊗ₜ[R] c) :
    (toConv (h.comp q) * toConv g).ofConv c = h u * g c := by
  rw [AlgHom.convMul_apply]
  have he : (Algebra.TensorProduct.lift (h.comp q) g (fun _ _ ↦ .all _ _)).toLinearMap =
      (Algebra.TensorProduct.lift h g (fun _ _ ↦ .all _ _)).toLinearMap ∘ₗ
        TensorProduct.map q.toLinearMap LinearMap.id := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  have hh := LinearMap.congr_fun he (Coalgebra.comul (R := R) c)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hh
  rw [ofConv_toConv, ofConv_toConv, hh, hc, Algebra.TensorProduct.lift_tmul]

section DualWeight

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M] [Module.Finite R M] [Module.Projective R M]

attribute [local instance] TauCeti.Comodule.dual

/-- The coefficient of a dual weight covector is a left semi-invariant
for the inverse character on the whole subgroup quotient. -/
theorem map_comul_left_matrixCoefficient_of_dual_weight
    (I : HopfIdeal R H) (χ : GroupLike R (H ⧸ I.toIdeal))
    (φ : Module.Dual R M) (hφ : φ ∈ I.weightSpace (Module.Dual R M) χ) (m : M) :
    TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap LinearMap.id
        (Coalgebra.comul (R := R) (Comodule.matrixCoefficient (C := H) φ m)) =
      _root_.HopfAlgebraStruct.antipode R χ.val ⊗ₜ[R] Comodule.matrixCoefficient (C := H) φ m := by
  let q := Ideal.Quotient.mkₐ R I.toIdeal
  let s : H →ₗ[R] H := _root_.HopfAlgebraStruct.antipode R
  let t : (H ⧸ I.toIdeal) →ₗ[R] (H ⧸ I.toIdeal) := _root_.HopfAlgebraStruct.antipode R
  let c := Comodule.matrixCoefficient (C := H) φ m
  have hq (x : H) : q.toLinearMap (s x) = t (q.toLinearMap x) := by
    exact BialgHomClass.map_antipode (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal) x
  have hs (x : H) : s (s x) = x := TauCeti.HopfAlgebra.antipode_antipode x
  have hr := I.map_comul_matrixCoefficient_of_mem_weightSpace χ hφ (Module.Dual.eval R M m)
  rw [Comodule.matrixCoefficient_dual_eval, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply] at hr
  exact left_tensor_of_right_antipode q.toLinearMap s t hq hs (Coalgebra.comul (R := R) c)
    c χ.val hr

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- Left multiplication by a point of the whole subgroup scales the degree-one chart coordinate by the value of the inverse dual character. -/
theorem left_mul_apply_matrixCoefficient_of_dual_weight
    (I : HopfIdeal R H) (χ : GroupLike R (H ⧸ I.toIdeal))
    (φ : Module.Dual R M) (hφ : φ ∈ I.weightSpace (Module.Dual R M) χ) (m : M)
    (h : (H ⧸ I.toIdeal) →ₐ[R] A) (g : H →ₐ[R] A) :
    (toConv (h.comp (Ideal.Quotient.mkₐ R I.toIdeal)) * toConv g).ofConv
        (Comodule.matrixCoefficient (C := H) φ m) =
      h (_root_.HopfAlgebraStruct.antipode R χ.val) * g (Comodule.matrixCoefficient (C := H) φ m) :=
  left_convolution_apply_of_comul (Ideal.Quotient.mkₐ R I.toIdeal) h g _ _
    (map_comul_left_matrixCoefficient_of_dual_weight I χ φ hφ m)

/-- The unit condition for the chart coordinate is preserved over every value algebra. -/
theorem isUnit_left_mul_apply_matrixCoefficient_iff
    (I : HopfIdeal R H) (χ : GroupLike R (H ⧸ I.toIdeal))
    (φ : Module.Dual R M) (hφ : φ ∈ I.weightSpace (Module.Dual R M) χ) (m : M)
    (h : (H ⧸ I.toIdeal) →ₐ[R] A) (g : H →ₐ[R] A) :
    IsUnit ((toConv (h.comp (Ideal.Quotient.mkₐ R I.toIdeal)) * toConv g).ofConv
        (Comodule.matrixCoefficient (C := H) φ m)) ↔
      IsUnit (g (Comodule.matrixCoefficient (C := H) φ m)) := by
  rw [left_mul_apply_matrixCoefficient_of_dual_weight I χ φ hφ m h g, IsUnit.mul_iff]
  refine and_iff_right ?_
  change IsUnit (h (_root_.HopfAlgebra.antipodeAlgHom R (H ⧸ I.toIdeal) χ.val))
  exact (χ.2.isUnit.map (_root_.HopfAlgebra.antipodeAlgHom R (H ⧸ I.toIdeal))).map h

end DualWeight

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightChartCoordinates
