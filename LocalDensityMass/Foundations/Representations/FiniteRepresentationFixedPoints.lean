import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionPointLabels
import LocalDensityMass.Foundations.FiniteGroups.FiniteRestriction

/-! Same representations have identical fixed groups through surjective
restriction, and through the finite Frobenius generator. -/
noncomputable section
namespace LocalDensityMass.ClosureScalarLift
universe u
variable {k : Type u} [Field k] [Fintype k]
/-- The closure automorphism type, retaining canonical base scalars. -/
abbrev Automorphism := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
def originalRingEquiv (σ : Automorphism (k := k)) : AlgebraicClosure k ≃+* AlgebraicClosure k := σ.toRingEquiv
omit [Fintype k] in
theorem originalRingEquiv_commutes (σ : Automorphism (k := k)) (a : k) :
    originalRingEquiv σ (algebraMap k (AlgebraicClosure k) a) = algebraMap k (AlgebraicClosure k) a := σ.commutes a
variable (σ : Automorphism (k := k))
local instance nativeClosureAlgebra : Algebra k (AlgebraicClosure k) :=
  ((algebraMap (AlgebraicClosure k) (AlgebraicClosure k)).comp (algebraMap k (AlgebraicClosure k))).toAlgebra

/-- Same entire closure automorphism, with the retained scalar structure. -/
def nativeAutomorphism : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k where
  __ := originalRingEquiv σ
  commutes' a := originalRingEquiv_commutes σ a

omit [Fintype k] in
theorem nativeAutomorphism_apply (x : AlgebraicClosure k) : nativeAutomorphism σ x = σ x := rfl

/-- Inverse normal restriction recovers the whole automorphism. -/
theorem nativeAutomorphism_restriction :
    BasedLattice.closureRestriction (AlgebraicClosure k) (nativeAutomorphism σ) = σ := by
  apply DFunLike.ext
  intro x
  have h := BasedLattice.closureRestriction_compatibility
    (AlgebraicClosure k) (nativeAutomorphism σ) x
  change σ x = BasedLattice.closureRestriction (AlgebraicClosure k) (nativeAutomorphism σ) x at h
  exact h.symm

/-- Surjectivity over the same closure. No claim for arbitrary further fields. -/
theorem nativeClosureRestriction_surjective :
    Function.Surjective (BasedLattice.closureRestriction (κ := k) (AlgebraicClosure k)) := by
  intro σ
  exact ⟨nativeAutomorphism σ, nativeAutomorphism_restriction σ⟩
end LocalDensityMass.ClosureScalarLift

namespace LocalDensityMass.RepresentationFixedPoints
universe u
variable {H J G : Type u} [Group H] [Group J] [Group G]

/-- Fixed groups of the same entire representation factor, retaining every value. -/
def restrictionFixedEquiv (ρ : H →* MulAut G) (τ : J →* MulAut G) (r : H →* J)
    (hs : Function.Surjective r) (hf : ρ = τ.comp r) : fixedSubgroup ρ ≃* fixedSubgroup τ where
  toFun x := ⟨x.val, fun γ => by
    obtain ⟨σ,rfl⟩ := hs γ
    have he := congrArg (fun q : H →* MulAut G => q σ x.val) hf
    exact he.symm.trans (x.property σ)⟩
  invFun x := ⟨x.val, fun σ =>
    (congrArg (fun q : H →* MulAut G => q σ x.val) hf).trans (x.property (r σ))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The subgroup fixed by one group automorphism. -/
def automorphismFixedSubgroup (a : MulAut G) : Subgroup G where
  carrier := {x | a x = x}
  one_mem' := a.map_one
  mul_mem' := fun {x y} hx hy => by change a (x*y) = x*y; rw [a.map_mul, hx, hy]
  inv_mem' := fun {x} hx => by change a x⁻¹ = x⁻¹; rw [a.map_inv, hx]

/-- A fixed element remains fixed under every nonnegative power of the actor. -/
theorem fixed_pow (a : MulAut G) (x : G) (h : a x = x) (n : ℕ) : (a^n) x = x := by
  induction n with
  | zero => rfl
  | succ n hn => rw [pow_succ']; change a ((a^n) x) = x; rw [hn, h]

/-- Every actor power gives a fixed subgroup equivalence, with all values unchanged. -/
def generatorFixedEquiv (ρ : H →* MulAut G) (f : H)
    (hg : ∀ γ : H, ∃ n : ℕ, f^n = γ) : fixedSubgroup ρ ≃* automorphismFixedSubgroup (ρ f) where
  toFun x := ⟨x.val, x.property f⟩
  invFun x := ⟨x.val, fun γ => by
    obtain ⟨n,rfl⟩ := hg γ
    rw [map_pow]
    exact fixed_pow (ρ f) x.val x.property n⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

end LocalDensityMass.RepresentationFixedPoints
