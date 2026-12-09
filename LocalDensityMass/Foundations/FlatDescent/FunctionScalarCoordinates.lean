import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerCoordinates

/-! Full right scalar recovery of finite-function coordinates.
Identity and tower coherence retain every field coefficient and index value. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FunctionScalar
universe u
variable {k K C D : Type u} [Field k] [Field K] [Algebra k K]
  [Fintype C] [DecidableEq C]
local instance scalarFunctionRight : Algebra K ((C → k) ⊗[k] K) := Algebra.TensorProduct.rightAlgebra

/-- Reindexing, without changing the class operations. -/
def reindex (e : C ≃ D) : (C → K) ≃ₐ[K] (D → K) where
  toFun f d := f (e.symm d)
  invFun f c := f (e c)
  left_inv f := by ext c; exact congrArg f (e.symm_apply_apply c)
  right_inv f := by ext d; exact congrArg f (e.apply_symm_apply d)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Entire true function recovery from right field tensors and class reindexing. -/
def recovery (e : C ≃ D) : (C → k) ⊗[k] K ≃ₐ[K] (D → K) :=
  (Algebra.TensorProduct.commRight k K (C → k)).symm.trans
    ((Algebra.TensorProduct.piScalarRight k K K C).trans (reindex (K := K) e))

theorem recovery_tmul (e : C ≃ D) (f : C → k) (a : K) (d : D) :
    recovery (k := k) (K := K) e (f ⊗ₜ[k] a) d = a * algebraMap k K (f (e.symm d)) := by
  change f (e.symm d) • a = _
  rw [Algebra.smul_def, mul_comm]

/-- COMPLETE scalar extension of an algebra equivalence has an inverse. -/
def extendEquiv {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (e : B ≃ₐ[k] S) :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    B ⊗[k] K ≃ₐ[K] S ⊗[k] K := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  exact { toRingEquiv := (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[k] K)).toRingEquiv
          commutes' := fun a => by
            change e 1 ⊗ₜ[k] a = 1 ⊗ₜ[k] a
            rw [map_one] }

theorem extendEquiv_hom {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (e : B ≃ₐ[k] S) :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (extendEquiv (K := K) e).toAlgHom = ComponentAffineField.coordinateMap K e.toAlgHom := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a => rfl

/-- Entire inverse scalar map retains the same inverse algebra coefficients. -/
theorem extendEquiv_symm_hom {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    (e : B ≃ₐ[k] S) :
    letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    (extendEquiv (K := K) e).symm.toAlgHom = ComponentAffineField.coordinateMap K e.symm.toAlgHom := by
  letI : Algebra K (B ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K (S ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => rfl

section Tower
variable {T V : Type u} [Field T] [Algebra k T] [Algebra K T] [IsScalarTower k K T]
  [Fintype D] [DecidableEq D]
local instance scalarFunctionDirectRight : Algebra T ((C → k) ⊗[k] T) := Algebra.TensorProduct.rightAlgebra
local instance scalarFunctionMiddleRight : Algebra T ((D → K) ⊗[K] T) := Algebra.TensorProduct.rightAlgebra
local instance scalarFunctionIteratedRight : Algebra T (((C → k) ⊗[k] K) ⊗[K] T) := Algebra.TensorProduct.rightAlgebra

/-- Whole two-step function recovery equals direct recovery after tensor cancellation. -/
theorem recovery_coherent (e : C ≃ D) (e' : D ≃ V) :
    (recovery (k := K) (K := T) e').toAlgHom.comp
      (ComponentAffineField.coordinateMap T (recovery (k := k) (K := K) e).toAlgHom) =
    (recovery (k := k) (K := T) (e.trans e')).toAlgHom.comp
      (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := T) (B := C → k)).toAlgHom := by
  let leftMap := (recovery (k := K) (K := T) e').toAlgHom.comp
    (ComponentAffineField.coordinateMap T (recovery (k := k) (K := K) e).toAlgHom)
  let rightMap := (recovery (k := k) (K := T) (e.trans e')).toAlgHom.comp
    (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := T) (B := C → k)).toAlgHom
  apply AlgHom.ext
  intro z
  change leftMap z = rightMap z
  induction z using TensorProduct.induction_on with
  | zero => exact leftMap.map_zero.trans rightMap.map_zero.symm
  | add x y hx hy =>
    exact (leftMap.map_add x y).trans
      ((congrArg₂ (fun f g : V → T => f+g) hx hy).trans (rightMap.map_add x y).symm)
  | tmul w t =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact leftMap.map_zero.trans rightMap.map_zero.symm
    | add x y hx hy =>
      rw [TensorProduct.add_tmul]
      exact (leftMap.map_add _ _).trans
        ((congrArg₂ (fun f g : V → T => f+g) hx hy).trans (rightMap.map_add _ _).symm)
    | tmul f a =>
      funext v
      change recovery (k := K) (K := T) e' (recovery (k := k) (K := K) e (f ⊗ₜ[k] a) ⊗ₜ[K] t) v =
        recovery (k := k) (K := T) (e.trans e')
          (ComponentFieldTower.towerEquiv (k := k) (K := K) (E := T) (B := C → k) ((f ⊗ₜ[k] a) ⊗ₜ[K] t)) v
      rw [recovery_tmul, recovery_tmul, ComponentFieldTower.towerEquiv_tmul, recovery_tmul, map_mul,
        ← IsScalarTower.algebraMap_apply k K T]
      change t * (algebraMap K T a * algebraMap k T (f (e.symm (e'.symm v)))) =
        (algebraMap K T a * t) * algebraMap k T (f (e.symm (e'.symm v)))
      rw [← mul_assoc, mul_comm t]
end Tower

section Identity
local instance scalarFunctionIdentityRight : Algebra k ((C → k) ⊗[k] k) := Algebra.TensorProduct.rightAlgebra
/-- Entire same-field recovery is the same right tensor identity. -/
theorem recovery_identity :
    recovery (k := k) (K := k) (Equiv.refl C) = ComponentFieldTower.identityEquiv (B := C → k) := by
  apply AlgEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f a =>
    funext c
    rw [recovery_tmul (k := k) (K := k) (Equiv.refl C),
      ComponentFieldTower.identityEquiv_tmul (k := k) (B := C → k)]
    rfl
end Identity

/-- Entire affine scheme square from a full algebra-map equality. -/
theorem schemeSquare {B R S U : Type u} [CommRing B] [CommRing R] [CommRing S] [CommRing U]
    [Algebra k B] [Algebra k R] [Algebra k S] [Algebra k U]
    (f : B →ₐ[k] S) (g : S →ₐ[k] R) (f' : B →ₐ[k] U) (g' : U →ₐ[k] R)
    (h : g.comp f = g'.comp f') :
    AffineEtaleReduction.affineMap g ≫ AffineEtaleReduction.affineMap f =
      AffineEtaleReduction.affineMap g' ≫ AffineEtaleReduction.affineMap f' := by
  rw [← AffineEtaleReduction.affineMap_comp, ← AffineEtaleReduction.affineMap_comp]
  exact congrArg AffineEtaleReduction.affineMap h

end LocalDensityMass.FunctionScalar
