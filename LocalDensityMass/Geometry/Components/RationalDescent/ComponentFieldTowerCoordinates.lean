import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentClosureScalarBridge

/-! Identity and tower coherence of the right scalar coordinates.
Tensor equivalences retain entire maps, inclusions and field scalars.
No separately transferred component group or quotient certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.ComponentFieldTower
universe u
variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
variable {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
local instance rightB : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance rightS : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
local instance directB : Algebra E (B ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance directS : Algebra E (S ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance iteratedB : Algebra E ((B ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance iteratedS : Algebra E ((S ⊗[k] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

/-- The same algebra recovered from the two successive fibres. -/
def towerEquiv : (B ⊗[k] K) ⊗[K] E ≃ₐ[E] B ⊗[k] E :=
  (Algebra.TensorProduct.commRight K E (B ⊗[k] K)).symm.trans
    ((ComponentClosureScalar.rightCancel (k := k) (K := K)).trans
      (Algebra.TensorProduct.commRight k E B))

theorem towerEquiv_tmul (b : B) (a : K) (e : E) :
    towerEquiv (k := k) (K := K) ((b ⊗ₜ[k] a) ⊗ₜ[K] e) =
      b ⊗ₜ[k] (algebraMap K E a * e) := by
  change Algebra.TensorProduct.commRight k E B
    (ComponentClosureScalar.rightCancel (k := k) (K := K) (e ⊗ₜ[K] (b ⊗ₜ[k] a))) = _
  rw [ComponentClosureScalar.rightCancel_tmul]
  rfl

theorem towerEquiv_symm_tmul (b : B) (e : E) :
    (towerEquiv (k := k) (K := K)).symm (b ⊗ₜ[k] e) =
      (b ⊗ₜ[k] (1 : K)) ⊗ₜ[K] e := by
  apply (towerEquiv (k := k) (K := K)).injective
  rw [AlgEquiv.apply_symm_apply, towerEquiv_tmul, map_one, one_mul]

/-- Entire comparison, including every coefficient, commutes with tower recovery. -/
theorem towerEquiv_natural (φ : B →ₐ[k] S) :
    (towerEquiv (k := k) (K := K) (B := S)).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (ComponentAffineField.coordinateMap K φ)) =
    (ComponentAffineField.coordinateMap E φ).comp
      (towerEquiv (k := k) (K := K) (B := B)).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add] at *; exact congrArg₂ (· + ·) hx hy
  | tmul w e =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [AlgHom.comp_apply, TensorProduct.add_tmul, map_add] at *; exact congrArg₂ (· + ·) hx hy
    | tmul b a =>
      change towerEquiv (k := k) (K := K) ((φ b ⊗ₜ[k] a) ⊗ₜ[K] e) =
        ComponentAffineField.coordinateMap E φ (towerEquiv (k := k) (K := K) ((b ⊗ₜ[k] a) ⊗ₜ[K] e))
      rw [towerEquiv_tmul, towerEquiv_tmul]
      rfl

/-- Base-field identity with the same right scalar convention. -/
def identityEquiv :
    letI : Algebra k (B ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    B ⊗[k] k ≃ₐ[k] B :=
  (Algebra.TensorProduct.commRight k k B).symm.trans (Algebra.TensorProduct.lid k B)

theorem identityEquiv_tmul (b : B) (a : k) :
    identityEquiv (b ⊗ₜ[k] a) = a • b := rfl

theorem identityEquiv_symm_apply (b : B) : identityEquiv.symm b = b ⊗ₜ[k] (1 : k) := by
  apply identityEquiv.injective
  rw [AlgEquiv.apply_symm_apply, identityEquiv_tmul, one_smul]

theorem identityEquiv_natural (φ : B →ₐ[k] S) :
    letI : Algebra k (B ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra k (S ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    (identityEquiv (B := S)).toAlgHom.comp (ComponentAffineField.coordinateMap k φ) =
      φ.comp (identityEquiv (B := B)).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add] at *; exact congrArg₂ (· + ·) hx hy
  | tmul b a => exact (map_smul φ a b).symm

/-- The entire tower comparison is an iso of affine schemes over E. -/
def towerIso :
    AffineEtaleReduction.affine (A := E) (B ⊗[k] E) ≅
      AffineEtaleReduction.affine (A := E) ((B ⊗[k] K) ⊗[K] E) :=
  ComponentAffine.algebraIso (towerEquiv (k := k) (K := K))

/-- Whole Spec square for the map. The Over iso retains E projection. -/
theorem towerIso_natural (φ : B →ₐ[k] S) :
    AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E φ) ≫
      (towerIso (k := k) (K := K) (B := B)).hom =
    (towerIso (k := k) (K := K) (B := S)).hom ≫
      AffineEtaleReduction.affineMap
        (ComponentAffineField.coordinateMap E (ComponentAffineField.coordinateMap K φ)) := by
  change AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E φ) ≫
      AffineEtaleReduction.affineMap (towerEquiv (k := k) (K := K) (B := B)).toAlgHom =
    AffineEtaleReduction.affineMap (towerEquiv (k := k) (K := K) (B := S)).toAlgHom ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap E (ComponentAffineField.coordinateMap K φ))
  rw [← AffineEtaleReduction.affineMap_comp, ← AffineEtaleReduction.affineMap_comp]
  exact congrArg AffineEtaleReduction.affineMap (towerEquiv_natural φ).symm

/-- Both algebraic projections: every element and the full E structure. -/
theorem towerEquiv_tmul_one_tmul_one (b : B) :
    towerEquiv (k := k) (K := K) ((b ⊗ₜ[k] (1 : K)) ⊗ₜ[K] (1 : E)) =
      b ⊗ₜ[k] (1 : E) := by
  rw [towerEquiv_tmul, map_one, one_mul]

theorem towerEquiv_scalar (e : E) :
    towerEquiv (k := k) (K := K) (algebraMap E ((B ⊗[k] K) ⊗[K] E) e) =
      algebraMap E (B ⊗[k] E) e :=
  towerEquiv.commutes e

/-- Base-field identity gives an Over-k iso. -/
def identityIso :
    letI : Algebra k (B ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    AffineEtaleReduction.affine (A := k) B ≅ AffineEtaleReduction.affine (A := k) (B ⊗[k] k) :=
  ComponentAffine.algebraIso identityEquiv

theorem identityIso_natural (φ : B →ₐ[k] S) :
    letI : Algebra k (B ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra k (S ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
    AffineEtaleReduction.affineMap φ ≫ (identityIso (B := B)).hom =
      (identityIso (B := S)).hom ≫ AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap k φ) := by
  change AffineEtaleReduction.affineMap φ ≫ AffineEtaleReduction.affineMap (identityEquiv (B := B)).toAlgHom =
    AffineEtaleReduction.affineMap (identityEquiv (B := S)).toAlgHom ≫
      AffineEtaleReduction.affineMap (ComponentAffineField.coordinateMap k φ)
  rw [← AffineEtaleReduction.affineMap_comp, ← AffineEtaleReduction.affineMap_comp]
  exact congrArg AffineEtaleReduction.affineMap (identityEquiv_natural φ).symm

section Coherence
variable {T : Type u} [Field T] [Algebra k T] [Algebra K T] [Algebra E T]
  [IsScalarTower k K T] [IsScalarTower k E T] [IsScalarTower K E T]
local instance finalB : Algebra T (B ⊗[k] T) := Algebra.TensorProduct.rightAlgebra
local instance middleB : Algebra T ((B ⊗[k] K) ⊗[K] T) := Algebra.TensorProduct.rightAlgebra
local instance lastB : Algebra T ((B ⊗[k] E) ⊗[E] T) := Algebra.TensorProduct.rightAlgebra
local instance tripleB : Algebra T (((B ⊗[k] K) ⊗[K] E) ⊗[E] T) := Algebra.TensorProduct.rightAlgebra

/-- Entire associativity of successive recovery, with scalar towers. -/
theorem towerEquiv_coherent :
    (towerEquiv (k := k) (K := E) (E := T) (B := B)).toAlgHom.comp
      (ComponentAffineField.coordinateMap T (towerEquiv (k := k) (K := K) (E := E) (B := B)).toAlgHom) =
    (towerEquiv (k := k) (K := K) (E := T) (B := B)).toAlgHom.comp
      (towerEquiv (k := K) (K := E) (E := T) (B := B ⊗[k] K)).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [AlgHom.comp_apply, map_add] at *; exact congrArg₂ (· + ·) hx hy
  | tmul w t =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [AlgHom.comp_apply, TensorProduct.add_tmul, map_add] at *; exact congrArg₂ (· + ·) hx hy
    | tmul v e =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [AlgHom.comp_apply, TensorProduct.add_tmul, map_add] at *; exact congrArg₂ (· + ·) hx hy
      | tmul b a =>
        change towerEquiv (k := k) (K := E) (E := T)
            ((towerEquiv (k := k) (K := K) (E := E) ((b ⊗ₜ[k] a) ⊗ₜ[K] e)) ⊗ₜ[E] t) =
          towerEquiv (k := k) (K := K) (E := T)
            (towerEquiv (k := K) (K := E) (E := T) (((b ⊗ₜ[k] a) ⊗ₜ[K] e) ⊗ₜ[E] t))
        rw [towerEquiv_tmul, towerEquiv_tmul, towerEquiv_tmul, towerEquiv_tmul, map_mul]
        rw [← IsScalarTower.algebraMap_apply K E T a, mul_assoc]
end Coherence

end LocalDensityMass.ComponentFieldTower
