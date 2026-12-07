import LocalDensityMass.Foundations.LinearAlgebra.LeftPrincipalLinearSplit
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Cardinality

/-! Finite-coordinate induction proves submodule freeness over the NONCOMMUTATIVE left-principal domain. No commutative PID theorem is invoked. -/
noncomputable section
namespace LocalDensityMass.LeftPrincipalSubmoduleFree
open Module
universe u v
variable {R : Type u} [Ring R] [NoZeroDivisors R] [IsPrincipalIdealRing R]

/-- First coordinate on the submodule. -/
def head {n : ℕ} (N : Submodule R (Fin (n+1) → R)) : N →ₗ[R] R where
  toFun x := (x : Fin (n+1) → R) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entire remaining coordinates on the first-coordinate kernel. -/
def kernelTail {n : ℕ} (N : Submodule R (Fin (n+1) → R)) :
    LinearMap.ker (head N) →ₗ[R] (Fin n → R) where
  toFun x i := (x.val.val : Fin (n+1) → R) i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernelTail_injective {n : ℕ} (N : Submodule R (Fin (n+1) → R)) :
    Function.Injective (kernelTail N) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => congrFun h j) i
  have hx : (x.val.val : Fin (n+1) → R) 0 = 0 := x.property
  have hy : (y.val.val : Fin (n+1) → R) 0 = 0 := y.property
  exact hx.trans hy.symm

/-- Every submodule of R^n is finite and free,including n=0. -/
theorem free_finite_pi (n : ℕ) (N : Submodule R (Fin n → R)) :
    Module.Free R N ∧ Module.Finite R N := by
  induction n with
  | zero =>
    let b : Basis (Fin 0) R N := Basis.empty N
    exact ⟨Module.Free.of_basis b,
      Module.Finite.of_surjective b.equivFun.symm.toLinearMap b.equivFun.symm.surjective⟩
  | succ n ih =>
    let π := head N
    let K := LinearMap.ker π
    let τ := kernelTail N
    obtain ⟨hfree,hfinite⟩ := ih (LinearMap.range τ)
    letI := hfree
    letI := hfinite
    let e := LinearEquiv.ofInjective τ (kernelTail_injective N)
    letI : Module.Free R K := Module.Free.of_equiv e.symm
    letI : Module.Finite R K := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
    by_cases hzero : LinearMap.range π = ⊥
    · have hK : K = ⊤ := by
        apply top_unique
        intro x _
        change π x = 0
        have hx : π x ∈ LinearMap.range π := ⟨x,rfl⟩
        rw [hzero] at hx
        exact hx
      let ek := LinearEquiv.ofTop K hK
      exact ⟨Module.Free.of_equiv ek,Module.Finite.of_surjective ek.toLinearMap ek.surjective⟩
    · obtain ⟨es⟩ := LeftPrincipalLinearSplit.split_of_nonzero_range π hzero
      exact ⟨Module.Free.of_equiv es,Module.Finite.of_surjective es.toLinearMap es.surjective⟩

/-- Exact finite-basis form of Milne14.50,over a possibly noncommutative ring. -/
theorem free_finite_of_basis {ι : Type*} [Fintype ι] {M : Type v}
    [AddCommGroup M] [Module R M] (b : Basis ι R M) (N : Submodule R M) :
    Module.Free R N ∧ Module.Finite R N := by
  let e := (b.reindex (Fintype.equivFin ι)).equivFun
  let O := N.map e.toLinearMap
  obtain ⟨hfree,hfinite⟩ := free_finite_pi (Fintype.card ι) O
  letI := hfree
  letI := hfinite
  let en := N.equivMapOfInjective e.toLinearMap e.injective
  exact ⟨Module.Free.of_equiv en.symm,
    Module.Finite.of_surjective en.symm.toLinearMap en.symm.surjective⟩

/-- Full finite-free ambient statement;chosen basis has finite index. -/
theorem free_finite [Nontrivial R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    Module.Free R N ∧ Module.Finite R N := by
  let b := Module.Free.chooseBasis R M
  letI : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
  letI : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  exact free_finite_of_basis b N

end LocalDensityMass.LeftPrincipalSubmoduleFree
