import LocalDensityMass.Geometry.Components.RationalDescent.FiniteFieldCoordinateFrobeniusBasic

/-! Tensor reducedness over a finite field, including zero algebras.
The q-power algebra map is injective on each reduced factor; field
flatness and its whole tensor law derive reducedness without a certificate. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.FiniteFieldReducedTensor
universe u
variable (k : Type u) [Field k] [Fintype k]
variable (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The genuine q-power algebra map is injective on a reduced receiving ring. -/
theorem frobenius_injective [IsReduced R] :
    Function.Injective (FiniteFieldScheme.coordinateFrobenius k R) := by
  intro x y h
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine ⟨Fintype.card k, ?_⟩
  change FiniteFieldScheme.coordinateFrobenius k R (x-y) = 0
  rw [map_sub, h, sub_self]

/-- All mixed tensor coefficients give the same q-power map. -/
theorem frobenius_tensor :
    FiniteFieldScheme.coordinateFrobenius k (R ⊗[k] S) =
      Algebra.TensorProduct.map (FiniteFieldScheme.coordinateFrobenius k R)
        (FiniteFieldScheme.coordinateFrobenius k S) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    change (r ⊗ₜ[k] s) ^ Fintype.card k = _
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.map_tmul]
    rfl

/-- Field-flat tensor injection yields injectivity of whole tensor q-power. -/
theorem tensor_frobenius_injective [IsReduced R] [IsReduced S] :
    Function.Injective (FiniteFieldScheme.coordinateFrobenius k (R ⊗[k] S)) := by
  rw [frobenius_tensor]
  exact TensorProduct.map_injective_of_flat_flat
    (FiniteFieldScheme.coordinateFrobenius k R).toLinearMap
    (FiniteFieldScheme.coordinateFrobenius k S).toLinearMap
    (frobenius_injective k R) (frobenius_injective k S)

/-- Literal tensor product of ANY two reduced algebras over the finite field
is reduced. No finite type, nonzero or smoothness assumption is used. -/
theorem reduced [IsReduced R] [IsReduced S] : IsReduced (R ⊗[k] S) := by
  apply (isReduced_iff_pow_one_lt (Fintype.card k) Fintype.one_lt_card).mpr
  intro z hz
  apply tensor_frobenius_injective k R S
  exact hz.trans (map_zero _).symm
end LocalDensityMass.FiniteFieldReducedTensor
