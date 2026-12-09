import LocalDensityMass.Lattice.HyperbolicResidueProjection
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-! Scalar-extended quadratic comparisons for the canonical
quotients in the one-plane case of Lemma `lem:beta-hyperbolic-extension`. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [CommRing T] [Algebra κ T] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (s : ℕ)

attribute [local instance] originalResidualModule originalResidualTower

local notation "M" => multiHyperbolicSum D L (fun _ : Fin 1 => s)
local notation "Σ" => hyperbolicOnePlaneSplitting D L s
local notation "Qₗ" i:max => ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)
local notation "Qₘ" i:max => ScalarExtension.quadratic (T := T) (residualQuadratic D (M) i)

/-- The plane in the receiving coordinates has quadratic polynomial `ab`. -/
def hyperbolicReceivingPlaneQuadratic (T : Type u) [CommRing T] :
    QuadraticForm T (Fin 2 → T) :=
  QuadraticMap.linMulLin (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2))

/-- Off the added scale the existing tensor equivalence preserves the whole
quadratic polynomial. -/
def hyperbolicResidualIsometryOff (i : ℕ) (hi : i ≠ s) :
    (Qₘ i).IsometryEquiv (Qₗ i) := by
  let e := L.hyperbolicResidualTensorEquivOff D (T := T) s i hi
  have h : (Qₗ i).comp e.toLinearMap = Qₘ i := by
    apply baseChange_ext
    intro z
    change (Qₗ i) (e ((1 : T) ⊗ₜ[κ] z)) = (Qₘ i) ((1 : T) ⊗ₜ[κ] z)
    simp only [e, hyperbolicResidualTensorEquivOff, LinearEquiv.baseChange_tmul,
      ScalarExtension.quadratic_tmul, mul_one]
    exact congrArg (algebraMap κ T) (Σ.residualEquivOff_quadratic i hi z).symm
  exact { toLinearEquiv := e, map_app' := fun z => congrArg (fun q => q z) h }

/-- At the added scale the existing tensor equivalence splits the whole
quadratic polynomial as the old form and the hyperbolic plane. -/
def hyperbolicResidualIsometryAt :
    (Qₘ s).IsometryEquiv ((Qₗ s).prod (hyperbolicReceivingPlaneQuadratic T)) := by
  let e := L.hyperbolicResidualTensorEquivAt D (T := T) s
  let Q := (Qₗ s).prod (hyperbolicReceivingPlaneQuadratic T)
  have h : Q.comp e.toLinearMap = Qₘ s := by
    apply baseChange_ext
    intro z
    change Q (e ((1 : T) ⊗ₜ[κ] z)) = (Qₘ s) ((1 : T) ⊗ₜ[κ] z)
    simp only [Q, e, hyperbolicResidualTensorEquivAt,
      LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, QuadraticMap.prod_apply,
      hyperbolicReceivingPlaneQuadratic, QuadraticMap.linMulLin_apply, LinearMap.proj_apply,
      ScalarExtension.quadratic_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_one]
    rw [Σ.residualEquivAt_quadratic, map_add, map_mul]
  exact { toLinearEquiv := e, map_app' := fun z => congrArg (fun q => q z) h }

end LocalDensityMass.BasedLattice
