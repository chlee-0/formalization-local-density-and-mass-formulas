import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.Hochschild
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# The normalized integral on the coordinate ring of a diagonalizable group

For an abelian group `M` in multiplicative notation, the identity coefficient
of `A[M]` is the degree-zero coefficient in Conrad, Remark B.2.4. For an additive
group of characters use `Multiplicative M`. This is Mathlib's group-algebra Hopf
structure. On an affine base its relative spectrum carries the group object
from `AlgebraicGeometry.instGrpObjSpecAsOverSpec` in
`Mathlib.AlgebraicGeometry.Group.Affine`, giving `D_S(M)`. The proof uses the
coordinate ring directly.

The coefficient map is `TauCeti.Comodule.monoidCoeff`.
-/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.Hochschild

universe u v

variable (A : Type u) (M : Type v) [CommRing A] [CommGroup M]

private theorem identityCoeff_leftInvariant (b : MonoidAlgebra A M) :
    LinearMap.tensorComponent (Comodule.monoidCoeff A M 1) (Coalgebra.comul (R := A) b) =
      Comodule.monoidCoeff A M 1 b • (1 : MonoidAlgebra A M) := by
  classical
  have h :
      LinearMap.tensorComponent (Comodule.monoidCoeff A M 1) ∘ₗ
        Coalgebra.comul (R := A) (A := MonoidAlgebra A M) =
      (LinearMap.id.smulRight (1 : MonoidAlgebra A M)) ∘ₗ Comodule.monoidCoeff A M 1 := by
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, MonoidAlgebra.comul_single,
      CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.tensorComponent_tmul,
      LinearMap.smulRight_apply, LinearMap.id_apply]
    by_cases hg : g = 1
    · subst g
      rw [← MonoidAlgebra.one_def]
    · simp only [Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg hg, zero_smul]
  exact LinearMap.congr_fun h b

/-- The degree-zero coefficient is a normalized left integral on `A[M]`. -/
def groupAlgebraIntegral : NormalizedLeftIntegral A (MonoidAlgebra A M) where
  toLinearMap := Comodule.monoidCoeff A M 1
  map_one := by simp only [Comodule.monoidCoeff_apply, MonoidAlgebra.coeff_one_one]
  leftInvariant := identityCoeff_leftInvariant A M

/-- The integral reads the coefficient of the trivial character. -/
@[simp] theorem groupAlgebraIntegral_apply (b : MonoidAlgebra A M) :
    (groupAlgebraIntegral A M).toLinearMap b = b.coeff 1 :=
  Comodule.monoidCoeff_apply A M 1 b

end LocalDensityMass.Foundations.ConradB35.Hochschild
