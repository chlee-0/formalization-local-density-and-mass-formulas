import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExtremalWeightComponents
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-! Weight projection on the contragredient comodule is adjoint to projection at the inverse weight. -/

noncomputable section

open TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightProjection

open ExtremalWeightComponents

private theorem monoidCoeff_antipode_inv {k X : Type*} [CommRing k] [CommGroup X]
    (i : X) (z : MonoidAlgebra k X) :
    monoidCoeff k X i⁻¹ (HopfAlgebra.antipode k z) = monoidCoeff k X i z := by
  classical
  have h : (monoidCoeff k X i⁻¹).comp (HopfAlgebra.antipode k) = monoidCoeff k X i := by
    apply MonoidAlgebra.lhom_ext'
    intro j
    apply LinearMap.ext
    intro a
    change monoidCoeff k X i⁻¹ (HopfAlgebra.antipode k (MonoidAlgebra.single j a)) =
      monoidCoeff k X i (MonoidAlgebra.single j a)
    simp [MonoidAlgebra.antipode_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, inv_inj]
  exact LinearMap.congr_fun h z

variable {k H X M : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup X]
  [AddCommGroup M] [Module k M] [Comodule k H M]

private theorem apply_projection_eq_monoidCoeff (p : H →ₗc[k] MonoidAlgebra k X)
    (i : X) (θ : Module.Dual k M) (v : M) :
    θ (projection p i v) = monoidCoeff k X i (p (matrixCoefficient (C := H) θ v)) := by
  letI : Comodule k (MonoidAlgebra k X) M := Comodule.Corestrict p
  change θ (weightProj k X M i v) = _
  rw [weightProj_apply, ← CoalgHom.matrixCoefficient_corestrict p θ v, matrixCoefficient_def]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_def] using
    LinearMap.congr_fun (LinearMap.comp_tensorComponent θ (monoidCoeff k X i))
      (coact (R := k) (C := MonoidAlgebra k X) v)

variable [Module.Finite k M]

attribute [local instance] TauCeti.Comodule.dual

/-- In the dual of the representation, the projection at the inverse
character sends a covector to its composition with the weight projection. -/
theorem projection_inv_dual (π : H →ₐc[k] MonoidAlgebra k X)
    (i : X) (θ : Module.Dual k M) :
    projection π.toCoalgHom i⁻¹ θ = θ.comp (projection π.toCoalgHom i) := by
  apply LinearMap.ext
  intro v
  calc
    (projection π.toCoalgHom i⁻¹ θ) v =
        monoidCoeff k X i⁻¹ (π (matrixCoefficient (C := H) (Module.Dual.eval k M v) θ)) :=
      apply_projection_eq_monoidCoeff π.toCoalgHom i⁻¹ (Module.Dual.eval k M v) θ
    _ = monoidCoeff k X i⁻¹ (HopfAlgebra.antipode k (π (matrixCoefficient (C := H) θ v))) := by
      rw [matrixCoefficient_dual_eval, BialgHomClass.map_antipode]
    _ = monoidCoeff k X i (π (matrixCoefficient (C := H) θ v)) :=
      monoidCoeff_antipode_inv i _
    _ = (θ.comp (projection π.toCoalgHom i)) v :=
      (apply_projection_eq_monoidCoeff π.toCoalgHom i θ v).symm

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.DualWeightProjection
