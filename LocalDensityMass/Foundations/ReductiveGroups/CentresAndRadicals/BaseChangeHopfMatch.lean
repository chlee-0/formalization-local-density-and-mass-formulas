import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ResidueGroupComultiplication
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Base change of comultiplications, counits and intertwinings

Let `K/k` be a field extension.

* `baseChangeComul_tmul_one`; `baseChangeCounit εR : K ⊗[k] R →ₐ[K] K` and
  `baseChangeCounit_tmul_one`.
* For a commutative `k`-bialgebra `Q`, Mathlib's tensor bialgebra `K ⊗[k] Q` over `K` has
  `comulAlgHom_baseChange : Bialgebra.comulAlgHom K (K ⊗[k] Q) = baseChangeComul (comulAlgHom k Q)`
  and `counitAlgHom_baseChange : … = baseChangeCounit (counitAlgHom k Q)`.
* For an algebra isomorphism `e : Q ≃ₐ[k] T` intertwining comultiplications (resp. counits),
  `K ⊗ e = Algebra.TensorProduct.congr AlgEquiv.refl e` intertwines the base-changed ones
  (`baseChangeComul_congr`, `baseChangeCounit_congr`).

These identities compare the scalar extensions of the centre quotient and the comultiplication
and counit of the pulled-back group.
-/

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section Defs
variable {R : Type u} [CommRing R] [Algebra k R]

theorem baseChangeComul_tmul_one (δR : R →ₐ[k] R ⊗[k] R) (r : R) :
    baseChangeComul (K := K) δR ((1 : K) ⊗ₜ r) =
      Algebra.TensorProduct.productMap
        (((Algebra.TensorProduct.includeLeft :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight)
        (((Algebra.TensorProduct.includeRight :
            K ⊗[k] R →ₐ[K] (K ⊗[k] R) ⊗[K] (K ⊗[k] R)).restrictScalars k).comp
          Algebra.TensorProduct.includeRight) (δR r) := by
  simp only [baseChangeComul, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply]

/-- The base change to `K` of a counit `εR` on `R`. -/
noncomputable def baseChangeCounit (εR : R →ₐ[k] k) : K ⊗[k] R →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId k K).comp εR)
    (fun _ _ => Commute.all _ _)

theorem baseChangeCounit_tmul_one (εR : R →ₐ[k] k) (r : R) :
    baseChangeCounit (K := K) εR ((1 : K) ⊗ₜ r) = algebraMap k K (εR r) := by
  simp [baseChangeCounit]

end Defs

section TensorBialgebra
variable {Q : Type u} [CommRing Q] [Bialgebra k Q]

/-- Mathlib's base-change bialgebra `K ⊗[k] Q` has comultiplication `baseChangeComul`. -/
theorem comulAlgHom_baseChange :
    Bialgebra.comulAlgHom K (K ⊗[k] Q) = baseChangeComul (Bialgebra.comulAlgHom k Q) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro q
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
    rw [baseChangeComul_tmul_one]
    simp only [Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
    generalize (Coalgebra.comul (R := k) q : Q ⊗[k] Q) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.one_def]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- Mathlib's base-change bialgebra `K ⊗[k] Q` has counit `baseChangeCounit`. -/
theorem counitAlgHom_baseChange :
    Bialgebra.counitAlgHom K (K ⊗[k] Q) = baseChangeCounit (Bialgebra.counitAlgHom k Q) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro q
    simp [baseChangeCounit]

end TensorBialgebra

section Congr
variable {Q T : Type u} [CommRing Q] [Algebra k Q] [CommRing T] [Algebra k T]

theorem congr_toAlgHom_tmul_one (e : Q ≃ₐ[k] T) (q : Q) :
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toAlgHom ((1 : K) ⊗ₜ q) =
      (1 : K) ⊗ₜ e q := rfl

theorem baseChangeComul_congr (δQ : Q →ₐ[k] Q ⊗[k] Q) (δT : T →ₐ[k] T ⊗[k] T)
    (e : Q ≃ₐ[k] T) (hδ : δT.comp e.toAlgHom = (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp δQ) :
    (baseChangeComul (K := K) δT).comp
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toAlgHom =
      (Algebra.TensorProduct.map
          (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toAlgHom
          (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toAlgHom).comp
        (baseChangeComul (K := K) δQ) := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro q
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [congr_toAlgHom_tmul_one, baseChangeComul_tmul_one, baseChangeComul_tmul_one]
    have h : δT (e q) = (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (δQ q) :=
      AlgHom.congr_fun hδ q
    rw [h]
    generalize δQ q = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [congr_toAlgHom_tmul_one]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem baseChangeCounit_congr (εQ : Q →ₐ[k] k) (εT : T →ₐ[k] k)
    (e : Q ≃ₐ[k] T) (hε : εT.comp e.toAlgHom = εQ) :
    (baseChangeCounit (K := K) εT).comp
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).toAlgHom =
      baseChangeCounit (K := K) εQ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.ext
    intro q
    have h : εT (e q) = εQ q := AlgHom.congr_fun hε q
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [congr_toAlgHom_tmul_one, baseChangeCounit_tmul_one, baseChangeCounit_tmul_one, h]

end Congr

end LocalDensityMass.Foundations.ReductiveGroups
