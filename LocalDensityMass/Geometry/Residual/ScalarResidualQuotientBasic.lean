import LocalDensityMass.Geometry.Kernel.SchemeKernel.QuadraticKernelAmbientBasic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Exact quotient transport through the scalar norm and kernel maps.
The quotient remains the whole quadratic kernel quotient, without saturation. -/
noncomputable section
open TensorProduct
namespace LocalDensityMass
universe u
namespace ScalarResidualQuotient
variable {A O M N : Type u} [CommRing A] [CommRing O] [Algebra A O]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module O N]
    [Module A N] [IsScalarTower A O N]
variable (Z : Submodule A M) (Z' : Submodule O N) (e : O ⊗[A] M ≃ₗ[O] N)
    (hZ : LinearMap.range (e.toLinearMap.comp (Z.subtype.baseChange O)) = Z')

/-- The ordinary tensor quotient equivalence follows the same whole scalar map. -/
def quotientEquivA : O ⊗[A] (M ⧸ Z) ≃ₗ[A] N ⧸ Z' := by
  let q := TensorProduct.tensorQuotientEquiv O Z
  let f := e.restrictScalars A
  have h : Submodule.map f.toLinearMap
      (LinearMap.range (TensorProduct.map (LinearMap.id : O →ₗ[A] O) Z.subtype)) =
        Z'.restrictScalars A := by
    ext x
    change (∃ w, (∃ z, TensorProduct.map LinearMap.id Z.subtype z = w) ∧ e w = x) ↔ x ∈ Z'
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      rw [← hZ]
      exact ⟨z, rfl⟩
    · intro hx
      rw [← hZ] at hx
      obtain ⟨z, rfl⟩ := hx
      refine ⟨TensorProduct.map (LinearMap.id : O →ₗ[A] O) Z.subtype z, ⟨z, rfl⟩, ?_⟩
      rfl
  let g := Submodule.Quotient.equiv
    (LinearMap.range (TensorProduct.map (LinearMap.id : O →ₗ[A] O) Z.subtype))
    (Z'.restrictScalars A) f h
  exact q.trans g

@[simp] theorem quotientEquivA_tmul_mk (a : O) (x : M) :
    quotientEquivA Z Z' e hZ (a ⊗ₜ[A] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e (a ⊗ₜ[A] x)) := rfl

/-- The quotient comparison is genuinely linear over the receiving ring. -/
def quotientEquiv : O ⊗[A] (M ⧸ Z) ≃ₗ[O] N ⧸ Z' := by
  let f := quotientEquivA Z Z' e hZ
  let g : O ⊗[A] (M ⧸ Z) →ₗ[O] N ⧸ Z' :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro a w
        induction w using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero, RingHom.id_apply]
        | add w z hw hz => simpa only [smul_add, map_add, RingHom.id_apply] using congrArg₂ (· + ·) hw hz
        | tmul b z =>
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Z z
          simp only [f, smul_tmul', quotientEquivA_tmul_mk, RingHom.id_apply]
          rw [← smul_tmul', e.map_smul, Submodule.Quotient.mk_smul] }
  exact LinearEquiv.ofBijective g f.bijective

@[simp] theorem quotientEquiv_tmul_mk (a : O) (x : M) :
    quotientEquiv Z Z' e hZ (a ⊗ₜ[A] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e (a ⊗ₜ[A] x)) := rfl

end ScalarResidualQuotient
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
open Module IsLocalRing
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
    {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The intrinsic kernel and its ambient image have the same vectors. -/
def quadraticKernelAmbientEquiv (i : ℕ) :
    L.quadraticKernel D i ≃ₗ[A] L.quadraticKernelAmbient D i :=
  Submodule.equivMapOfInjective (L.normLattice D.uniformizer i).subtype
    Subtype.val_injective (L.quadraticKernel D i)

end LocalDensityMass.BasedLattice
