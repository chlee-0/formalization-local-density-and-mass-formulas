import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroSchemeLift
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linearization of the entire square-zero kernel on an affine test.
The coordinate of a tangent vector `d` at `r` is `ε(r) + d([r - ε(r)])`. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R C : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing C] [Algebra A C] (I : Ideal C)

/-- The kernel of coefficient reduction at a test algebra. -/
abbrev ReductionKernel :=
  (AlgHom.mapValue (H := R) (Ideal.Quotient.mkₐ A I)).ker

theorem sqZero_mul (hI : I ^ 2 = ⊥) {x y : C} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rwa [← pow_two, hI, Ideal.mem_bot] at h

private abbrev basePoint : Points A R C := 1

private theorem point_difference_mem (p : ReductionKernel (A := A) (R := R) I) (r : R) :
    p.val.ofConv r - (basePoint : Points A R C).ofConv r ∈ I := by
  have h := congrArg (fun q : Points A R (C ⧸ I) => q.ofConv r) p.property
  rw [← (AlgHom.mapValue (H := R) (Ideal.Quotient.mkₐ A I)).map_one] at h
  exact Ideal.Quotient.eq.mp h

/-- The difference from the identity in a first-order kernel, as a cotangent functional. -/
def kernelFunctional (hI : I ^ 2 = ⊥) (p : ReductionKernel (A := A) (R := R) I) :
    TauCeti.Bialgebra.CotangentSpace A R →ₗ[A] I := by
  let U := TauCeti.Bialgebra.AugmentationIdeal A R
  let d : R →ₗ[A] I :=
    (p.val.ofConv.toLinearMap - (basePoint : Points A R C).ofConv.toLinearMap).codRestrict
      (I.restrictScalars A) (point_difference_mem I p)
  refine Ideal.Cotangent.lift (d.comp (U.subtype.restrictScalars A)) ?_
  intro x y
  have hx : Coalgebra.counit (R := A) (x : R) = 0 := x.property
  have hy : Coalgebra.counit (R := A) (y : R) = 0 := y.property
  have hpx : p.val.ofConv x ∈ I := by
    simpa only [AlgHom.convOne_apply, hx, map_zero, sub_zero] using point_difference_mem I p x
  have hpy : p.val.ofConv y ∈ I := by
    simpa only [AlgHom.convOne_apply, hy, map_zero, sub_zero] using point_difference_mem I p y
  apply Subtype.ext
  change p.val.ofConv ((x : R) * (y : R)) -
    (basePoint : Points A R C).ofConv ((x : R) * (y : R)) = 0
  simp only [map_mul, AlgHom.convOne_apply, hx, hy, map_zero, zero_mul, sub_zero]
  exact sqZero_mul I hI hpx hpy

theorem kernelFunctional_cotangentMap (hI : I ^ 2 = ⊥)
    (p : ReductionKernel (A := A) (R := R) I) (r : R) :
    (kernelFunctional I hI p (TauCeti.Bialgebra.cotangentMap A R r) : C) =
      p.val.ofConv r - (basePoint : Points A R C).ofConv r := by
  rw [TauCeti.Bialgebra.cotangentMap_apply, kernelFunctional, Ideal.Cotangent.lift_toCotangent]
  change p.val.ofConv (r - algebraMap A R (Coalgebra.counit (R := A) r)) -
    (basePoint : Points A R C).ofConv (r - algebraMap A R (Coalgebra.counit (R := A) r)) = _
  simp only [map_sub, AlgHom.commutes, AlgHom.convOne_apply, sub_self, sub_zero]

/-- A tangent functional gives a point of the first-order kernel. -/
def pointOfFunctional (hI : I ^ 2 = ⊥) (d : TauCeti.Bialgebra.CotangentSpace A R →ₗ[A] I) :
    ReductionKernel (A := A) (R := R) I := by
  let e : R →ₐ[A] C := (basePoint : Points A R C).ofConv
  let δ : R →ₗ[A] C := (I.subtype.restrictScalars A).comp
    (d.comp (TauCeti.Bialgebra.cotangentMap A R))
  have hmem (r : R) : δ r ∈ I := (d _).property
  let f : R →ₐ[A] C := AlgHom.ofLinearMap (e.toLinearMap + δ)
    (by simp [δ, TauCeti.Bialgebra.cotangentMap_one])
    (fun x y => by
      change e (x * y) + δ (x * y) = (e x + δ x) * (e y + δ y)
      have hd : δ (x * y) = e x * δ y + e y * δ x := by
        simp only [δ, LinearMap.comp_apply, TauCeti.Bialgebra.cotangentMap_mul,
          map_add, map_smul, e, AlgHom.convOne_apply, Algebra.smul_def]
      rw [map_mul, hd, add_mul, mul_add, mul_add, sqZero_mul I hI (hmem x) (hmem y)]
      ring)
  refine ⟨toConv f, ?_⟩
  change AlgHom.mapValue (Ideal.Quotient.mkₐ A I) (toConv f) = 1
  rw [← (AlgHom.mapValue (H := R) (Ideal.Quotient.mkₐ A I)).map_one]
  apply ofConv_injective
  ext r
  change (Ideal.Quotient.mk I) (e r + δ r) = (Ideal.Quotient.mk I) (e r)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem r), add_zero]

@[simp] theorem pointOfFunctional_apply (hI : I ^ 2 = ⊥)
    (d : TauCeti.Bialgebra.CotangentSpace A R →ₗ[A] I) (r : R) :
    (pointOfFunctional I hI d).val.ofConv r =
      (1 : Points A R C).ofConv r + (d (TauCeti.Bialgebra.cotangentMap A R r) : C) := rfl

/-- The first-order convolution formula on all coordinates. -/
theorem kernel_mul_apply (hI : I ^ 2 = ⊥)
    (p q : ReductionKernel (A := A) (R := R) I) (r : R) :
    (p.val * q.val).ofConv r =
      p.val.ofConv r + q.val.ofConv r - (1 : Points A R C).ofConv r := by
  let e : Points A R C := 1
  have hl (t : R ⊗[A] R) :
      pair p.val q.val t = pair p.val e t + pair e q.val t - pair e e t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul x y =>
      have hz := sqZero_mul I hI (point_difference_mem I p x) (point_difference_mem I q y)
      simp only [pair, Algebra.TensorProduct.lift_tmul]
      linear_combination hz
  have ht := hl (Coalgebra.comul (R := A) r)
  simp only [pair, ← AlgHom.convMul_apply, e, mul_one, one_mul] at ht
  exact ht

/-- The entire first-order kernel is the additive group of cotangent functionals. -/
def kernelCotangentEquiv (hI : I ^ 2 = ⊥) :
    Multiplicative (TauCeti.Bialgebra.CotangentSpace A R →ₗ[A] I) ≃*
      ReductionKernel (A := A) (R := R) I where
  toFun d := pointOfFunctional I hI d.toAdd
  invFun p := Multiplicative.ofAdd (kernelFunctional I hI p)
  left_inv d := by
    apply Multiplicative.toAdd.injective
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (TauCeti.Bialgebra.AugmentationIdeal A R).toCotangent_surjective x
    rw [← TauCeti.Bialgebra.cotangentMap_augmentation]
    apply Subtype.ext
    change (kernelFunctional I hI (pointOfFunctional I hI d.toAdd)
      (TauCeti.Bialgebra.cotangentMap A R (x : R)) : C) =
        (d.toAdd (TauCeti.Bialgebra.cotangentMap A R (x : R)) : C)
    simp only [kernelFunctional_cotangentMap, pointOfFunctional_apply, add_sub_cancel_left]
  right_inv p := by
    apply Subtype.ext
    apply ofConv_injective
    ext r
    simp [kernelFunctional_cotangentMap]
  map_mul' d e := by
    apply Subtype.ext
    apply ofConv_injective
    ext r
    change (pointOfFunctional I hI (d.toAdd + e.toAdd)).val.ofConv r =
      ((pointOfFunctional I hI d.toAdd).val * (pointOfFunctional I hI e.toAdd).val).ofConv r
    rw [kernel_mul_apply I hI]
    simp only [pointOfFunctional_apply, LinearMap.add_apply, Submodule.coe_add]
    ring

/-- Flatness identifies the entire extended ideal with `J ⊗[A] C`. -/
def flatIdealTensorEquiv (J : Ideal A) [Module.Flat A C] :
    (J ⊗[A] C) ≃ₗ[A] extendedIdeal (C := C) J := by
  let f : J ⊗[A] C →ₗ[A] C := (TensorProduct.lid A C).toLinearMap.comp (J.subtype.rTensor C)
  have hf : Function.Injective f := (TensorProduct.lid A C).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := C) J.subtype Subtype.val_injective)
  have hr : LinearMap.range f = (extendedIdeal (C := C) J).restrictScalars A := by
    dsimp only [f]
    rw [LinearMap.range_comp, Submodule.map_range_rTensor_subtype_lid, Ideal.smul_top_eq_map]
  exact (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)

/-- Tensor description of the reduction kernel using the cotangent dual before scalar
reduction. The description is defined on every flat affine coefficient algebra. -/
def flatKernelTensorEquiv (J : Ideal A) (hJ : J ^ 2 = ⊥) [Module.Flat A C]
    [Algebra.Smooth A R] :
    Multiplicative ((Module.Dual A (TauCeti.Bialgebra.CotangentSpace A R) ⊗[A] J) ⊗[A] C) ≃*
      ReductionKernel (A := A) (R := R) (extendedIdeal (C := C) J) := by
  let P := TauCeti.Bialgebra.CotangentSpace A R
  let e : ((Module.Dual A P ⊗[A] J) ⊗[A] C) ≃ₗ[A] (P →ₗ[A] extendedIdeal J) :=
    (TensorProduct.assoc A _ _ C).trans
      (((flatIdealTensorEquiv (C := C) J).lTensor (Module.Dual A P)).trans
        (dualTensorHomEquiv A P (extendedIdeal (C := C) J)))
  exact e.toAddEquiv.toMultiplicative.trans (kernelCotangentEquiv _ (extendedIdeal_sq J hJ))

end
end LocalDensityMass.Foundations.ConradB35
