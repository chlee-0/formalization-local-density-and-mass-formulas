import LocalDensityMass.Foundations.FiniteGroups.SemilinearRecoveryCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerCoordinates

/-! Compatible field automorphisms commute with the same whole tensor inclusion
and its recovered coordinates. The only compatibility premise is the
ordinary equation on field scalars. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.SemilinearTower
universe u
variable {k K E B : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [CommRing B] [Algebra k B]
local instance rightK : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightE : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance iteratedE : Algebra E ((B ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

/-- Literal scalar inclusion through the retained canonical tensor tower. -/
def inclusion : B ⊗[k] K →+* B ⊗[k] E :=
  (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := E) (B := B)).toRingHom.comp
    Algebra.TensorProduct.includeLeftRingHom

theorem inclusion_tmul (b : B) (a : K) :
    inclusion (E := E) (b ⊗ₜ[k] a) = b ⊗ₜ[k] algebraMap K E a := by
  change ComponentFieldTower.towerEquiv ((b ⊗ₜ[k] a) ⊗ₜ[K] (1 : E)) = _
  rw [ComponentFieldTower.towerEquiv_tmul, mul_one]

/-- Entire semilinear scalar square, not just its pure tensor coefficients. -/
theorem scalar_natural (σ : K ≃ₐ[k] K) (τ : E ≃ₐ[k] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (z : B ⊗[k] K) :
    TensorScalarComponent.ringEquiv B τ (inclusion (E := E) z) =
      inclusion (E := E) (TensorScalarComponent.ringEquiv B σ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  | tmul b a => rw [inclusion_tmul, TensorScalarComponent.ringEquiv_tmul,
      TensorScalarComponent.ringEquiv_tmul, inclusion_tmul, h]

omit [IsScalarTower k K E] in
/-- Ordinary field compatibility also gives the inverse scalar equation. -/
theorem inverse_compatible (σ : K ≃ₐ[k] K) (τ : E ≃ₐ[k] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (a : K) :
    τ.symm (algebraMap K E a) = algebraMap K E (σ.symm a) := by
  apply τ.injective
  rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply]

variable {C R : Type u} [CommRing C] [CommRing R]

/-- Whole recovered scalar square follows from the old/new recovery square. -/
theorem recovered_natural (ρ : B ⊗[k] K ≃+* C) (α : B ⊗[k] E ≃+* R)
    (j : C →+* R) (hsquare : ∀ z, j (ρ z) = α (inclusion (E := E) z))
    (σ : K ≃ₐ[k] K) (τ : E ≃ₐ[k] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    (SemilinearRecovery.conjugate α (TensorScalarComponent.ringEquiv B τ)).toRingHom.comp j =
      j.comp (SemilinearRecovery.conjugate ρ (TensorScalarComponent.ringEquiv B σ)).toRingHom :=
  SemilinearRecovery.conjugate_natural ρ α (inclusion (E := E)) j
    (TensorScalarComponent.ringEquiv B σ) (TensorScalarComponent.ringEquiv B τ)
    hsquare (scalar_natural σ τ h)

end LocalDensityMass.SemilinearTower
