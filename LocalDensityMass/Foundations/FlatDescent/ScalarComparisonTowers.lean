import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSplitCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerCoordinates

/-! Complete right scalar recoveries and coordinate maps commute with
field towers. Tensor identities retain every source coefficient. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ScalarComparison
universe u
variable {k K B S U : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
local instance compareRightB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance compareRightS : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance compareRightU : Algebra K (U ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Entire scalar coordinate maps compose before any specialization. -/
theorem coordinateMap_comp (f : B →ₐ[k] S) (g : S →ₐ[k] U) :
    ComponentAffineField.coordinateMap K (g.comp f) =
      (ComponentAffineField.coordinateMap K g).comp (ComponentAffineField.coordinateMap K f) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rfl
end LocalDensityMass.ScalarComparison

namespace LocalDensityMass.ScalarComparison
universe u
variable {k J K E B R : Type u} [Field k] [Field J] [Field K] [Field E]
  [Algebra k J] [Algebra k K] [Algebra k E] [Algebra J K] [Algebra J E] [Algebra K E]
  [IsScalarTower k J K] [IsScalarTower k J E] [IsScalarTower J K E] [IsScalarTower k K E]
  [CommRing B] [Algebra k B] [CommRing R] [Algebra J R]
local instance compareMiddleB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance compareMiddleR : Algebra K (R ⊗[J] K) := Algebra.TensorProduct.rightAlgebra
local instance compareDirectB : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance compareDirectR : Algebra E (R ⊗[J] E) := Algebra.TensorProduct.rightAlgebra
local instance compareIteratedB : Algebra E ((B ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance compareIteratedR : Algebra E ((R ⊗[J] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

/-- Entire residue/geometric recovery square under every further tower. -/
theorem rightExtend_tower (e : J ⊗[k] B ≃ₐ[J] R) :
    (ComponentFieldTower.towerEquiv (k := J) (K := K) (E := E) (B := R)).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (ComponentRecovery.rightExtend (E := K) e).toAlgHom) =
    (ComponentRecovery.rightExtend (E := E) e).toAlgHom.comp
      (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := E) (B := B)).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add] at *; exact congrArg₂ (· + ·) hx hy
  | tmul w a =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [AlgHom.comp_apply, TensorProduct.add_tmul, map_add] at *; exact congrArg₂ (· + ·) hx hy
    | tmul b d =>
      change ComponentFieldTower.towerEquiv (k := J) (K := K) (E := E) (B := R)
        (ComponentRecovery.rightExtend (E := K) e (b ⊗ₜ[k] d) ⊗ₜ[K] a) =
      ComponentRecovery.rightExtend (E := E) e
        (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := E) (B := B) ((b ⊗ₜ[k] d) ⊗ₜ[K] a))
      rw [ComponentRecovery.rightExtend_tmul, ComponentFieldTower.towerEquiv_tmul,
        ComponentFieldTower.towerEquiv_tmul, ComponentRecovery.rightExtend_tmul]
end LocalDensityMass.ScalarComparison
