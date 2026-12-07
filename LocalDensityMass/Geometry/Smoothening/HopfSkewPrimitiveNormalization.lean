import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Primitive

/-! Group-like inversion reuses the existing Mathlib antipode laws.
This is the comparison needed after arbitrary scalar extension. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.HopfSkewPrimitiveNormalization
universe u
variable {k R : Type u} [CommRing k] [CommRing R] [HopfAlgebra k R]

/-- A normalized skew primitive vanishes when the primitive kernel does. -/
theorem eq_zero (hP : ∀ r : R, Bialgebra.IsPrimitiveElem k r → r=0)
    (a b : R) (ha : Coalgebra.comul (R := k) a = a ⊗ₜ[k] a)
    (hε : Coalgebra.counit (R := k) a = 1)
    (hb : Coalgebra.comul (R := k) b = a ⊗ₜ[k] b + b ⊗ₜ[k] a) : b=0 := by
  have hg : IsGroupLikeElem k a := ⟨hε,ha⟩
  have hp : Bialgebra.IsPrimitiveElem k (b * HopfAlgebra.antipode k a) := by
    apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
    change (Bialgebra.comulAlgHom k R) (b * HopfAlgebra.antipode k a) = _
    rw [map_mul]
    change Coalgebra.comul (R := k) b *
      Coalgebra.comul (R := k) (HopfAlgebra.antipode k a) = _
    rw [hb,hg.antipode.comul_eq_tmul_self,add_mul,
      Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      hg.mul_antipode_cancel]
  have hz := hP _ hp
  calc
    b = (b * HopfAlgebra.antipode k a) * a := by
      rw [mul_assoc,hg.antipode_mul_cancel,mul_one]
    _ = 0 := by rw [hz,zero_mul]
end LocalDensityMass.HopfSkewPrimitiveNormalization
