import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
Coordinates for the full polar form, retaining both quadratic diagonals.
The symplectic basis is supplied by TauCeti's alternating-form theorem;
no splitness or inverse of two is used. This is the coordinate step of the
trace-Arf argument in the Local density manuscript (full polar convention).
-/

noncomputable section
open scoped BigOperators
open Module

namespace LocalDensityMass

universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local instance {I : Type*} : DecidableEq I := Classical.decEq I

private theorem quadratic_sum_of_polar_zero {I : Type*} [Fintype I]
    (Q : QuadraticForm k V) (v : I → V)
    (hv : ∀ i j, Q.polarBilin (v i) (v j) = 0) :
    Q (∑ i, v i) = ∑ i, Q (v i) := by
  classical
  rw [Q.map_sum]
  have hz : ∑ ij ∈ (Finset.univ : Finset I).sym2 with ¬ ij.IsDiag,
      QuadraticMap.polarSym2 Q (ij.map v) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨i, j⟩ := p
    simpa only [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk,
      ← QuadraticMap.polarBilin_apply_apply] using hv i j
  rw [hz, add_zero]

private theorem quadratic_paired_sum {I : Type*} [Fintype I]
    (Q : QuadraticForm k V) (e f : I → V)
    (hee : ∀ i j, Q.polarBilin (e i) (e j) = 0)
    (hff : ∀ i j, Q.polarBilin (f i) (f j) = 0)
    (hef : ∀ i j, Q.polarBilin (e i) (f j) = if i = j then 1 else 0)
    (x y : I → k) :
    Q ((∑ i, x i • e i) + ∑ i, y i • f i) =
      ∑ i, (Q (e i) * (x i)^2 + x i * y i + Q (f i) * (y i)^2) := by
  classical
  have he : Q (∑ i, x i • e i) = ∑ i, Q (e i) * (x i)^2 := by
    rw [quadratic_sum_of_polar_zero Q _ (by
      intro i j
      simp [map_smul, LinearMap.smul_apply, hee])]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Q.map_smul]
    simp only [smul_eq_mul, pow_two]
    ring
  have hf : Q (∑ i, y i • f i) = ∑ i, Q (f i) * (y i)^2 := by
    rw [quadratic_sum_of_polar_zero Q _ (by
      intro i j
      simp [map_smul, LinearMap.smul_apply, hff])]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Q.map_smul]
    simp only [smul_eq_mul, pow_two]
    ring
  have hm : Q.polarBilin (∑ i, x i • e i) (∑ i, y i • f i) = ∑ i, x i * y i := by
    simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hef, mul_comm]
  rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, he, hf, hm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Every quadratic form with nondegenerate full polar form in characteristic two
has paired coordinates, including rank zero. Both diagonal Q-values remain. -/
theorem fullPolar_coordinates [CharP k 2] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
    (r : ℕ) (hdim : Module.finrank k V = 2 * r) :
    ∃ (b : Basis (Fin r ⊕ Fin r) k V)
      (C : ((Fin r → k) × (Fin r → k)) ≃ₗ[k] V),
      (∀ x y, C (x, y) = (∑ i, x i • b (Sum.inr i)) + ∑ i, y i • b (Sum.inl i)) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0) ∧
      (∀ x y, Q (C (x, y)) = ∑ i,
        (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2)) := by
  classical
  have ha : Q.polarBilin.IsAlt := by
    intro v
    change QuadraticMap.polar Q v v = 0
    rw [QuadraticMap.polar_self, two_smul]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨m, b, hb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J ha hB
  have hm : m = r := by
    have hc := Module.finrank_eq_card_basis b
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  subst m
  have hentry (i j : Fin r ⊕ Fin r) :
      Q.polarBilin (b i) (b j) = Matrix.J (Fin r) k i j := by
    rw [← LinearMap.BilinForm.toMatrix_apply]
    exact congrFun (congrFun hb i) j
  have hee (i j : Fin r) : Q.polarBilin (b (Sum.inr i)) (b (Sum.inr j)) = 0 := by
    simp [hentry, Matrix.J]
  have hff (i j : Fin r) : Q.polarBilin (b (Sum.inl i)) (b (Sum.inl j)) = 0 := by
    simp [hentry, Matrix.J]
  have hef (i j : Fin r) : Q.polarBilin (b (Sum.inr i)) (b (Sum.inl j)) =
      if i = j then 1 else 0 := by
    simp [hentry, Matrix.J, Matrix.one_apply]
  let C : ((Fin r → k) × (Fin r → k)) ≃ₗ[k] V :=
    (LinearEquiv.prodComm k (Fin r → k) (Fin r → k)).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin r) k k).symm.trans b.equivFun.symm)
  have hC (x y : Fin r → k) :
      C (x, y) = (∑ i, x i • b (Sum.inr i)) + ∑ i, y i • b (Sum.inl i) := by
    change b.equivFun.symm (Sum.elim y x) = _
    rw [b.equivFun_symm_apply, Fintype.sum_sum_type]
    exact add_comm _ _
  refine ⟨b, C, hC, hee, hff, hef, ?_⟩
  intro x y
  rw [hC]
  exact quadratic_paired_sum Q (fun i => b (Sum.inr i)) (fun i => b (Sum.inl i))
    hee hff (by
      intro i j
      by_cases hij : i = j <;> simpa [hij] using hef i j) x y

end LocalDensityMass

namespace LocalDensityMass

universe u

local instance {I : Type*} : DecidableEq I := Classical.decEq I

/-- Public access to the existing paired full-polar expansion, for GIVEN families.
This is a formulation around the unchanged private proof in this same module. -/
theorem fullPolar_quadratic_paired_sum {k V : Type u}
    [Field k] [AddCommGroup V] [Module k V] {I : Type*} [Fintype I]
    (Q : QuadraticForm k V) (e f : I → V)
    (hee : ∀ i j, Q.polarBilin (e i) (e j) = 0)
    (hff : ∀ i j, Q.polarBilin (f i) (f j) = 0)
    (hef : ∀ i j, Q.polarBilin (e i) (f j) = if i = j then 1 else 0)
    (x y : I → k) :
    Q ((∑ i, x i • e i) + ∑ i, y i • f i) =
      ∑ i, (Q (e i) * (x i)^2 + x i * y i + Q (f i) * (y i)^2) :=
  quadratic_paired_sum Q e f hee hff hef x y

end LocalDensityMass
