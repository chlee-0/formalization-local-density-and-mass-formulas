import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroPoints
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroCobar

/-! The Hochschild faces on affine points, including the two product faces in degree two. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {K H D V : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H]
  [CommRing D] [Algebra K D] [AddCommGroup V] [Module K V]

theorem pair_eq_productMap (x y : Points K H D) :
    pair x y = Algebra.TensorProduct.productMap x.ofConv y.ofConv := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [pair, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.productMap_apply_tmul]

/-- The three-variable evaluation map, with right-associated tensor factors. -/
def triplePair (x y z : Points K H D) : H ⊗[K] (H ⊗[K] H) →ₐ[K] D :=
  Algebra.TensorProduct.productMap x.ofConv (pair y z)

private theorem pair_comul (x y : Points K H D) (a : H) :
    pair x y (Coalgebra.comul (R := K) a) = (x * y).ofConv a :=
  (AlgHom.convMul_apply x y a).symm

private theorem triplePair_comul_left (x y z : Points K H D) (a b : H) :
    triplePair x y z (TensorProduct.assoc K H H H
      (Coalgebra.comul (R := K) a ⊗ₜ[K] b)) = pair (x * y) z (a ⊗ₜ[K] b) := by
  rw [pair_eq_productMap (x * y) z, Algebra.TensorProduct.productMap_apply_tmul, ← pair_comul]
  induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [TensorProduct.add_tmul, map_add, ht, hu, add_mul]
  | tmul t u =>
    simp only [TensorProduct.assoc_tmul, triplePair, Algebra.TensorProduct.productMap_apply_tmul,
      pair, Algebra.TensorProduct.lift_tmul, mul_assoc]

private theorem triplePair_comul_right (x y z : Points K H D) (a b : H) :
    triplePair x y z (a ⊗ₜ[K] Coalgebra.comul (R := K) b) =
      pair x (y * z) (a ⊗ₜ[K] b) := by
  rw [triplePair, Algebra.TensorProduct.productMap_apply_tmul, pair_comul] <;>
    simp only [pair, Algebra.TensorProduct.lift_tmul]

/-- Evaluating the alternating degree-one faces. -/
theorem cobarD1_pair (ρ : TauCeti.Comodule K H V) (x y : Points K H D) (m : V ⊗[K] H) :
    (pair x y).toLinearMap.lTensor V (cobarD1 ρ m) =
      (pair x y).toLinearMap.lTensor V
        ((TensorProduct.assoc K V H H) (ρ.coact.rTensor H m)) -
      (x * y).ofConv.toLinearMap.lTensor V m + x.ofConv.toLinearMap.lTensor V m := by
  simp only [cobarD1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_add, map_sub]
  congr 1
  · congr 1
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul v a =>
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, pair_comul]
  · induction m using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul v a =>
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, appendUnit,
        LinearMap.flip_apply, TensorProduct.mk_apply, pair, Algebra.TensorProduct.lift_tmul,
        map_one, mul_one]

/-- Evaluating the alternating degree-two faces. -/
theorem cobarD2_triple (ρ : TauCeti.Comodule K H V)
    (x y z : Points K H D) (m : V ⊗[K] (H ⊗[K] H)) :
    (triplePair x y z).toLinearMap.lTensor V (cobarD2 ρ m) =
      (triplePair x y z).toLinearMap.lTensor V
        ((TensorProduct.assoc K V H (H ⊗[K] H)) (ρ.coact.rTensor (H ⊗[K] H) m)) -
      (pair (x * y) z).toLinearMap.lTensor V m +
      (pair x (y * z)).toLinearMap.lTensor V m - (pair x y).toLinearMap.lTensor V m := by
  simp only [cobarD2, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_add, map_sub]
  congr 1
  · congr 1
    · congr 1
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [map_add, ht, hu]
      | tmul v t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, ht, hu]
        | tmul a b =>
          simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
            LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, triplePair_comul_left]
    · induction m using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [map_add, ht, hu]
      | tmul v t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, ht, hu]
        | tmul a b =>
          simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, triplePair_comul_right]
  · induction m using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul v t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, ht, hu]
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, appendUnit,
          LinearMap.flip_apply, TensorProduct.mk_apply, triplePair,
          Algebra.TensorProduct.productMap_apply_tmul, pair, Algebra.TensorProduct.lift_tmul,
          map_one, mul_one]

end
end LocalDensityMass.Foundations.ConradB35
