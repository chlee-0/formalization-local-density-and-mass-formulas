import LocalDensityMass.Foundations.FiniteGroups.FiniteGeneratorShear
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.Finiteness.Basic

/-! Noncommutative finite torsion-free freeness by generator reduction.
The minimum ranges over all generating families of the fixed size. -/
noncomputable section
namespace LocalDensityMass.FiniteTorsionFreeEuclidean
open scoped BigOperators
universe u v
variable {R : Type u} [Ring R] [Nontrivial R] [NoZeroDivisors R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
variable (d : R → ℕ)
variable (div : ∀ f g : R, g ≠ 0 → ∃ q r : R, f=g*q+r ∧ (r=0 ∨ d r < d g))

include d div

/-- Minimal relation and shears produce a unit-coefficient relation
for a generating family of same size. -/
theorem unit_relation {n : ℕ} (r₀ : Fin n → M)
    (hr₀ : Submodule.span R (Set.range r₀)=⊤)
    (a₀ : Fin n → R) (ha₀ : Fintype.linearCombination R r₀ a₀=0)
    (i₀ : Fin n) (hi₀ : a₀ i₀ ≠ 0) :
    ∃ r : Fin n → M, Submodule.span R (Set.range r)=⊤ ∧
      ∃ a : Fin n → R, ∃ i : Fin n,
        a i=1 ∧ Fintype.linearCombination R r a=0 := by
  classical
  let P (b : ℕ) := ∃ r : Fin n → M, Submodule.span R (Set.range r)=⊤ ∧
    ∃ a : Fin n → R, Fintype.linearCombination R r a=0 ∧
      ∃ i : Fin n, a i ≠ 0 ∧ d (a i)=b
  have hex : ∃ b, P b := ⟨d (a₀ i₀),r₀,hr₀,a₀,ha₀,i₀,hi₀,rfl⟩
  obtain ⟨r,hr,a,ha,i,hi,hdeg⟩ := Nat.find_spec hex
  have hdiv (j : Fin n) : ∃ q : R, a j=a i*q := by
    by_cases hj : j=i
    · subst j
      exact ⟨1,(mul_one _).symm⟩
    obtain ⟨q,b,he,hb⟩ := div (a j) (a i) hi
    have hb0 : b=0 := by
      rcases hb with hb0 | hlt
      · exact hb0
      · by_contra hb0
        let r' := FiniteGeneratorShear.shear r i j q
        let a' := FiniteGeneratorShear.relationShear a i j q
        have hr' : Submodule.span R (Set.range r')=⊤ :=
          FiniteGeneratorShear.span_shear r hr i j (Ne.symm hj) q
        have ha' : Fintype.linearCombination R r' a'=0 :=
          (FiniteGeneratorShear.combination_shear r a i j (Ne.symm hj) q).trans ha
        have haj : a' j=b := by
          simp only [a',FiniteGeneratorShear.relationShear,Function.update_self]
          rw [he]
          abel
        have hm := Nat.find_min' hex (show P (d b) from
          ⟨r',hr',a',ha',j,by simpa only [haj] using hb0,congrArg d haj⟩)
        omega
    exact ⟨q,by simpa only [hb0,add_zero] using he⟩
  choose q hq using hdiv
  have hqi : q i=1 := by
    have h : a i*(q i-1)=0 := by rw [mul_sub,← hq i,mul_one,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi)
  have he : a i • (∑ j, q j • r j)=0 := by
    rw [Finset.smul_sum]
    simp_rw [← mul_smul,← hq]
    exact ha
  have hz : Fintype.linearCombination R r q=0 := by
    rw [Fintype.linearCombination_apply]
    exact (smul_eq_zero.mp he).resolve_left hi
  exact ⟨r,hr,q,i,hqi,hz⟩

/-- Every finite generating family yields freeness, with zero/empty case. -/
theorem free_of_span (n : ℕ) (r : Fin n → M)
    (hr : Submodule.span R (Set.range r)=⊤) : Module.Free R M := by
  classical
  induction n with
  | zero =>
    have hs : Function.Surjective (Fintype.linearCombination R r) :=
      (span_range_eq_top_iff_surjective_fintypeLinearCombination R r).mp hr
    haveI : Subsingleton M := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a,rfl⟩ := hs x
      obtain ⟨b,rfl⟩ := hs y
      exact congrArg (Fintype.linearCombination R r) (Subsingleton.elim a b)
    exact Module.Free.of_basis (Module.Basis.empty M : Module.Basis (Fin 0) R M)
  | succ n ih =>
    let f := Fintype.linearCombination R r
    have hs : Function.Surjective f :=
      (span_range_eq_top_iff_surjective_fintypeLinearCombination R r).mp hr
    by_cases hinj : Function.Injective f
    · letI : Module.Free R (Fin (n+1) → R) := Module.Free.of_basis (Pi.basisFun R (Fin (n+1)))
      exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj,hs⟩)
    · have hex : ∃ a : Fin (n+1) → R, f a=0 ∧ a ≠ 0 := by
        by_contra h
        apply hinj
        intro x y he
        apply sub_eq_zero.mp
        by_contra hxy
        exact h ⟨x-y,by rw [map_sub,he,sub_self],hxy⟩
      obtain ⟨a,ha,ha0⟩ := hex
      have hex' : ∃ i, a i ≠ 0 := by
        by_contra h
        apply ha0
        funext i
        by_contra hi
        exact h ⟨i,hi⟩
      obtain ⟨i,hi⟩ := hex'
      obtain ⟨r',hr',q,j,hq,hz⟩ := unit_relation d div r hr a ha i hi
      exact ih (fun l => r' (j.succAbove l))
        (FiniteGeneratorShear.span_delete r' hr' q j hq hz)

/-- Full finite torsion-free left module theorem, no commutative premise. -/
theorem free [Module.Finite R M] : Module.Free R M := by
  obtain ⟨n,r,hr⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact free_of_span d div n r hr

end LocalDensityMass.FiniteTorsionFreeEuclidean
