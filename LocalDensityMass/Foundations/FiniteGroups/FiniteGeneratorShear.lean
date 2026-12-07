import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Elementary changes of finite left module generators and entire
relation equations. Ring multiplication is never commuted. -/
noncomputable section
namespace LocalDensityMass.FiniteGeneratorShear
open scoped BigOperators
universe u v
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
variable {n : ℕ}

def shear (r : Fin n → M) (i j : Fin n) (q : R) : Fin n → M :=
  Function.update r i (r i+q • r j)

def relationShear (a : Fin n → R) (i j : Fin n) (q : R) : Fin n → R :=
  Function.update a j (a j-a i*q)

/-- The whole relation is unchanged by elementary generator shear. -/
theorem combination_shear (r : Fin n → M) (a : Fin n → R) (i j : Fin n)
    (hij : i ≠ j) (q : R) :
    Fintype.linearCombination R (shear r i j q) (relationShear a i j q) =
      Fintype.linearCombination R r a := by
  classical
  have ht (l : Fin n) : relationShear a i j q l • shear r i j q l =
      a l • r l + (if l=i then (a i*q) • r j else 0) -
        (if l=j then (a i*q) • r j else 0) := by
    by_cases hi : l=i
    · subst l
      simp [shear,relationShear,hij,Ne.symm hij,smul_add,mul_smul]
    · by_cases hj : l=j
      · subst l
        simp [shear,relationShear,hij,Ne.symm hij,sub_smul,mul_smul]
      · simp [shear,relationShear,hi,hj]
  simp only [Fintype.linearCombination_apply]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

/-- The sheared family still generates. No invertible-matrix supplied. -/
theorem span_shear (r : Fin n → M) (hr : Submodule.span R (Set.range r)=⊤)
    (i j : Fin n) (hij : i ≠ j) (q : R) :
    Submodule.span R (Set.range (shear r i j q))=⊤ := by
  classical
  let N := Submodule.span R (Set.range (shear r i j q))
  have hmem (l : Fin n) : shear r i j q l ∈ N := Submodule.subset_span ⟨l,rfl⟩
  have hle : Submodule.span R (Set.range r) ≤ N := by
    apply Submodule.span_le.mpr
    rintro x ⟨l,rfl⟩
    by_cases hl : l=i
    · subst l
      have hj : r j ∈ N := by simpa [shear,Ne.symm hij] using hmem j
      have hh := N.sub_mem (hmem i) (N.smul_mem q hj)
      simpa [shear] using hh
    · simpa [shear,hl] using hmem l
  apply top_unique
  rw [← hr]
  exact hle

/-- A literal coefficient1 relation deletes one generator,including n=0. -/
theorem span_delete (r : Fin (n+1) → M) (hr : Submodule.span R (Set.range r)=⊤)
    (a : Fin (n+1) → R) (i : Fin (n+1)) (hi : a i=1)
    (ha : Fintype.linearCombination R r a=0) :
    Submodule.span R (Set.range (fun j : Fin n => r (i.succAbove j)))=⊤ := by
  let N := Submodule.span R (Set.range (fun j : Fin n => r (i.succAbove j)))
  have hsum : (∑ j : Fin n, a (i.succAbove j) • r (i.succAbove j)) ∈ N := by
    apply N.sum_mem
    intro j _
    exact N.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  have he : r i + ∑ j : Fin n, a (i.succAbove j) • r (i.succAbove j) = 0 := by
    rw [Fintype.linearCombination_apply,Fin.sum_univ_succAbove _ i,hi,one_smul] at ha
    exact ha
  have himem : r i ∈ N := by
    have he' : r i = -(∑ j : Fin n, a (i.succAbove j) • r (i.succAbove j)) :=
      eq_neg_of_add_eq_zero_left he
    rw [he']
    exact N.neg_mem hsum
  have hle : Submodule.span R (Set.range r) ≤ N := by
    apply Submodule.span_le.mpr
    rintro x ⟨l,rfl⟩
    by_cases hl : l=i
    · rw [hl]
      exact himem
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hl
      exact Submodule.subset_span ⟨j,congrArg r hj⟩
  apply top_unique
  rw [← hr]
  exact hle

end LocalDensityMass.FiniteGeneratorShear
