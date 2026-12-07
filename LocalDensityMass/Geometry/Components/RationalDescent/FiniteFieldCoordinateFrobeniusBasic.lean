import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFieldScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]

/-- Q-power endomorphism of the k-algebra. -/
def coordinateFrobenius : R →ₐ[k] R := FiniteField.frobeniusAlgHom k R

theorem coordinateFrobenius_apply (r : R) : coordinateFrobenius k R r = r ^ Fintype.card k := rfl

/-- Every algebra map commutes with q-power on its whole domain. -/
theorem coordinateFrobenius_natural {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    f.comp (coordinateFrobenius k R) = (coordinateFrobenius k S).comp f := by
  ext r
  exact map_pow f r _

/-- Full tensor Frobenius is the map of both tensor factors. -/
theorem coordinateFrobenius_tensor :
    coordinateFrobenius k (R ⊗[k] R) =
      Algebra.TensorProduct.map (coordinateFrobenius k R) (coordinateFrobenius k R) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    change (r ⊗ₜ[k] s) ^ Fintype.card k = _
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.map_tmul]
    rfl

end LocalDensityMass.FiniteFieldScheme
