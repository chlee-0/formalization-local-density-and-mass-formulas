import LocalDensityMass.Foundations.GroupExtensions.MultiplicativeType.SplitCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The two character indices of the comultiplication of a split group algebra
coincide. Reading those indices after a Hopf map gives finite sums of products
of the two sets of coefficients of the comultiplication on the algebra. -/

noncomputable section

open scoped TensorProduct Classical

namespace LocalDensityMass.Foundations.ConradB35

open Coalgebra Bialgebra

variable {A R S M : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing S] [Algebra A S] [CommGroup M]

/-- The coefficient of the tensor basis vector with the indicated pair of labels. -/
def tensorCoefficient (i j : M) :
    MonoidAlgebra S M ⊗[S] MonoidAlgebra S M →ₗ[S] S :=
  (Finsupp.lapply (i, j)).comp
    ((MonoidAlgebra.basis M S).tensorProduct (MonoidAlgebra.basis M S)).repr.toLinearMap

@[simp]
theorem tensorCoefficient_tmul (i j : M) (x y : MonoidAlgebra S M) :
    tensorCoefficient (S := S) i j (x ⊗ₜ[S] y) = x.coeff i * y.coeff j := by
  simp [tensorCoefficient, Module.Basis.tensorProduct_repr_tmul_apply,
    MonoidAlgebra.basis, smul_eq_mul, mul_comm]

theorem tensorCoefficient_ext {x y : MonoidAlgebra S M ⊗[S] MonoidAlgebra S M}
    (h : ∀ i j : M, tensorCoefficient i j x = tensorCoefficient i j y) : x = y := by
  apply ((MonoidAlgebra.basis M S).tensorProduct (MonoidAlgebra.basis M S)).repr.injective
  apply Finsupp.ext
  rintro ⟨i, j⟩
  exact h i j

theorem tensorCoefficient_comul (i j : M) (x : MonoidAlgebra S M) :
    tensorCoefficient i j (comul (R := S) x) = if i = j then x.coeff i else 0 := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    change tensorCoefficient i j (comul (R := S) (MonoidAlgebra.single m (1 : S))) =
      if i = j then (MonoidAlgebra.single m (1 : S)).coeff i else 0
    rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := S) (A := S) m).comul_eq_tmul_self,
      tensorCoefficient_tmul]
    by_cases hij : i = j
    · subst j
      by_cases him : m = i <;> simp [Finsupp.single_apply, him]
    · by_cases him : m = i
      · subst m
        simp [Finsupp.single_apply, hij]
      · simp [Finsupp.single_apply, him, hij]
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    split <;> simp
  | smul a x hx =>
    simp only [map_smul, MonoidAlgebra.coeff_smul_apply, hx]
    split <;> simp

theorem restrictSplit_counit (f : SplitHom A R M S) (r : R) :
    counit (R := S) (restrictSplit f r) = algebraMap A S (counit (R := A) r) := by
  have hf := AlgHom.congr_fun (BialgHom.counitAlgHom_comp f) (1 ⊗ₜ[A] r)
  have hr := AlgHom.congr_fun (Bialgebra.counitAlgHom_comp_includeRight
    (R := A) (A := S) (B := R)) r
  exact hf.trans hr

private theorem baseChange_comul_sum (r : R) {ι : Type*} (d : Coalgebra.Repr A r ι) :
    comul (R := S) ((1 : S) ⊗ₜ[A] r) =
      ∑ k ∈ d.index, ((1 : S) ⊗ₜ[A] d.left k) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] d.right k) := by
  rw [← Bialgebra.comulAlgHom_apply, TensorProduct.comulAlgHom_baseChange,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply, ← d.eq]
  simp only [TensorProduct.tmul_sum, map_sum,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

theorem restrictSplit_comul_sum (f : SplitHom A R M S) (r : R) {ι : Type*}
    (d : Coalgebra.Repr A r ι) :
    comul (R := S) (restrictSplit f r) =
      ∑ k ∈ d.index, restrictSplit f (d.left k) ⊗ₜ[S] restrictSplit f (d.right k) := by
  have hf := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) ((1 : S) ⊗ₜ[A] r)
  change Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
    (comul (R := S) ((1 : S) ⊗ₜ[A] r)) = comul (R := S) (restrictSplit f r) at hf
  rw [← hf, baseChange_comul_sum (S := S) r d, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Algebra.TensorProduct.map_tmul _ _ _ _

theorem restrictSplit_diagonal (f : SplitHom A R M S) (r : R) {ι : Type*}
    (d : Coalgebra.Repr A r ι) (i j : M) :
    (∑ k ∈ d.index, (restrictSplit f (d.left k)).coeff i *
      (restrictSplit f (d.right k)).coeff j) =
      if i = j then (restrictSplit f r).coeff i else 0 := by
  classical
  have h := congrArg (tensorCoefficient (S := S) i j) (restrictSplit_comul_sum f r d)
  simpa only [tensorCoefficient_comul, map_sum, tensorCoefficient_tmul] using h.symm

end LocalDensityMass.Foundations.ConradB35
