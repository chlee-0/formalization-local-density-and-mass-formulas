import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! An algebra endomorphism congruent to identity modulo a nilpotent
ideal square is bijective. Its difference raises powers. No dimension,
finite-generation or smoothness premise enters. -/
noncomputable section
namespace LocalDensityMass.NilpotentCotangentAutomorphism
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable (I : Ideal R) (f : R →ₐ[A] R) (hf : ∀ r, f r - r ∈ I ^ 2)

include hf in
/-- The entire linear difference raises every ideal power. -/
theorem difference_mem_pow (n : ℕ) {r : R} (hr : r ∈ I ^ n) : f r - r ∈ I ^ (n + 1) := by
  induction n generalizing r with
  | zero => simpa using (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (hf r)
  | succ n ih =>
    rw [pow_succ'] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro x hx y hy
      have hx' : f x ∈ I := by
        have h := I.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) (hf x)) hx
        simpa using h
      have h1 := Ideal.mul_mem_mul hx' (ih hy)
      have h2 := Ideal.mul_mem_mul (hf x) hy
      have hp1 : I * I ^ (n + 1) = I ^ (n + 1 + 1) := (pow_succ' I (n + 1)).symm
      have hp2 : I ^ 2 * I ^ n = I ^ (n + 1 + 1) := by rw [← pow_add]; congr 1; omega
      rw [hp1] at h1
      rw [hp2] at h2
      convert (I ^ (n + 1 + 1)).add_mem h1 h2 using 1
      rw [map_mul]
      ring
    · intro x y hx hy
      convert (I ^ (n + 1 + 1)).add_mem hx hy using 1
      rw [map_add]
      ring

include hf in
/-- Iterated differences lie in the corresponding entire ideal powers. -/
theorem difference_pow_mem (n : ℕ) (r : R) :
    ((f.toLinearMap - LinearMap.id : Module.End A R) ^ n) r ∈ I ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (f.toLinearMap - LinearMap.id : Module.End A R) n, Module.End.mul_apply]
    exact difference_mem_pow I f hf n ih

include hf in
/-- A vanishing ideal power kills the entire iterated linear difference. -/
theorem difference_nilpotent {n : ℕ} (hn : I ^ n = ⊥) :
    IsNilpotent (f.toLinearMap - LinearMap.id : Module.End A R) := by
  refine ⟨n, ?_⟩
  apply LinearMap.ext
  intro r
  exact Ideal.mem_bot.mp (hn ▸ difference_pow_mem I f hf n r)

include hf in
/-- The algebra endomorphism is bijective when its ideal is nilpotent. -/
theorem bijective {n : ℕ} (hn : I ^ n = ⊥) : Function.Bijective f := by
  have hunit := (difference_nilpotent I f hf hn).isUnit_add_one
  have he : (f.toLinearMap - LinearMap.id : Module.End A R) + 1 = f.toLinearMap := by
    change f.toLinearMap - LinearMap.id + LinearMap.id = f.toLinearMap
    exact sub_add_cancel _ _
  rw [he] at hunit
  exact (Module.End.isUnit_iff _).mp hunit

end LocalDensityMass.NilpotentCotangentAutomorphism
