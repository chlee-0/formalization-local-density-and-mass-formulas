import LocalDensityMass.Foundations.FlatDescent.ResidueTensorScalarTowerBasic

/-! The same residue tensor modules compared by balanced additive universal
maps. Reduction surjectivity supplies balancing. No failed equivalence provider
or replacement module is used. Both maps retain every coefficient. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass.ResidueTensorUniversal
universe u
variable (A k T M : Type u) [CommRing A] [CommRing k] [CommRing T]
  [Algebra A k] [Algebra A T] [Algebra k T] [IsScalarTower A k T]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower A k M]

/-- The pure-tensor pair, additive in both variables. -/
def pair (R X Y : Type u) [CommRing R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] : X →+ Y →+ X ⊗[R] Y where
  toFun x := { toFun := fun y => x ⊗ₜ[R] y
               map_zero' := by simp only [TensorProduct.tmul_zero]
               map_add' := TensorProduct.tmul_add x }
  map_zero' := by
    ext y
    change (0 : X) ⊗ₜ[R] y = 0
    simp only [TensorProduct.zero_tmul]
  map_add' := by intro x z; ext y; exact TensorProduct.add_tmul x z y

/-- Reduction-surjective balancing constructs the forward map on all
receiving coefficients, via the additive tensor universal property. -/
def toBaseTensor (h : Function.Surjective (algebraMap A k)) :
    T ⊗[k] M →ₗ[T] T ⊗[A] M := by
  letI : CompatibleSMul A k T M := ScalarResidualQuotient.residueCompatible A k T M h
  let f := TensorProduct.liftAddHom (R := k) (pair A T M)
    (fun b t x => TensorProduct.smul_tmul b t x)
  exact { toFun := f
          map_add' := f.map_add
          map_smul' := by
            intro t w
            induction w using TensorProduct.induction_on with
            | zero => simp only [smul_zero, map_zero, RingHom.id_apply]
            | tmul a x => rfl
            | add w z hw hz =>
              simpa only [smul_add, map_add, RingHom.id_apply] using congrArg₂ (· + ·) hw hz }

/-- A-balancing through the towers constructs the reverse
map, before any quotient group action or quadratic form is transported. -/
def toResidue : T ⊗[A] M →ₗ[T] T ⊗[k] M := by
  let f := TensorProduct.liftAddHom (R := A) (pair k T M)
    (fun a t x => TensorProduct.smul_tmul a t x)
  exact { toFun := f
          map_add' := f.map_add
          map_smul' := by
            intro t w
            induction w using TensorProduct.induction_on with
            | zero => simp only [smul_zero, map_zero, RingHom.id_apply]
            | tmul a x => rfl
            | add w z hw hz =>
              simpa only [smul_add, map_add, RingHom.id_apply] using congrArg₂ (· + ·) hw hz }

/-- Every receiving coefficient is retained by the forward map. -/
theorem toBaseTensor_tmul (h : Function.Surjective (algebraMap A k)) (t : T) (x : M) :
    toBaseTensor A k T M h (t ⊗ₜ[k] x) = t ⊗ₜ[A] x := rfl

/-- Every receiving coefficient is retained by the reverse map. -/
theorem toResidue_tmul (t : T) (x : M) :
    toResidue A k T M (t ⊗ₜ[A] x) = t ⊗ₜ[k] x := rfl

/-- Both universal maps are inverse on the whole residue tensor. -/
theorem toResidue_toBaseTensor (h : Function.Surjective (algebraMap A k)) (w : T ⊗[k] M) :
    toResidue A k T M (toBaseTensor A k T M h w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul t x => rfl

/-- Both universal maps are inverse on the whole A-tensor. -/
theorem toBaseTensor_toResidue (h : Function.Surjective (algebraMap A k)) (w : T ⊗[A] M) :
    toBaseTensor A k T M h (toResidue A k T M w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add w z hw hz => simp only [map_add, hw, hz]
  | tmul t x => rfl

/-- T-linear equivalence of the same tensor modules, with both maps proved. -/
def comparison (h : Function.Surjective (algebraMap A k)) :
    T ⊗[k] M ≃ₗ[T] T ⊗[A] M where
  toLinearMap := toBaseTensor A k T M h
  invFun := toResidue A k T M
  left_inv := toResidue_toBaseTensor A k T M h
  right_inv := toBaseTensor_toResidue A k T M h

/-- Both directions retain pure tensors,including zero receiving rings. -/
theorem comparison_tmul (h : Function.Surjective (algebraMap A k)) (t : T) (x : M) :
    comparison A k T M h (t ⊗ₜ[k] x) = t ⊗ₜ[A] x ∧
      (comparison A k T M h).symm (t ⊗ₜ[A] x) = t ⊗ₜ[k] x := ⟨rfl, rfl⟩
end LocalDensityMass.ResidueTensorUniversal

namespace LocalDensityMass.BasedLattice
open Module IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local instance universalResidualModule : Module κ (L.Residual D i) := L.residualModule D i
local instance universalResidualTower :
    letI : Algebra A κ := D.reduction.toAlgebra
    IsScalarTower A κ (L.Residual D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact L.residualModule_tower D i
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

/-- Reduction and quotient tower specialize the universal
comparison to the same residual module. No supplied scalar comparison is used. -/
def terminalResidueScalarComparison :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[A] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact ResidueTensorUniversal.comparison A κ T (L.Residual D i) D.reduction_surjective

/-- Both comparison directions preserve every receiving coefficient. -/
theorem terminalResidueScalarComparison_tmul (t : T) (z : L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.terminalResidueScalarComparison D i (t ⊗ₜ[κ] z) = t ⊗ₜ[A] z ∧
      (L.terminalResidueScalarComparison D i).symm (t ⊗ₜ[A] z) = t ⊗ₜ[κ] z := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact ResidueTensorUniversal.comparison_tmul A κ T (L.Residual D i) D.reduction_surjective t z
end LocalDensityMass.BasedLattice
