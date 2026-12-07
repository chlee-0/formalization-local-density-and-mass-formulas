import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-! Coordinate splitting over a possibly NONCOMMUTATIVE left-principal ring.
The chosen principal generator and its lift are constructed,not supplied. -/
noncomputable section
namespace LocalDensityMass.LeftPrincipalLinearSplit
universe u v
variable {R : Type u} [Ring R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The rank-one-plus-kernel map. Only left scalar multiplication. -/
def splitMap (π : V →ₗ[R] R) (u : V) : (R × LinearMap.ker π) →ₗ[R] V :=
  (LinearMap.toSpanSingleton R V u).coprod (LinearMap.ker π).subtype

@[simp] theorem splitMap_apply (π : V →ₗ[R] R) (u : V) (a : R) (z : LinearMap.ker π) :
    splitMap π u (a,z) = a • u + (z : V) := rfl

variable [NoZeroDivisors R]

theorem splitMap_injective (π : V →ₗ[R] R) (u : V) (g : R)
    (hu : π u = g) (hg : g ≠ 0) : Function.Injective (splitMap π u) := by
  rintro ⟨a,z⟩ ⟨b,w⟩ h
  have hz : π (z : V) = 0 := z.property
  have hw : π (w : V) = 0 := w.property
  have hc : a*g = b*g := by
    have hh := congrArg π h
    simpa only [splitMap_apply,map_add,map_smul,hz,hw,hu,add_zero,smul_eq_mul] using hh
  have hab : a=b := by
    apply sub_eq_zero.mp
    have hh : (a-b)*g=0 := by rw [sub_mul,hc,sub_self]
    exact (mul_eq_zero.mp hh).resolve_right hg
  refine Prod.ext hab ?_
  apply Subtype.ext
  have hh : a • u + (z : V) = b • u + (w : V) := h
  rw [hab] at hh
  exact add_left_cancel hh

variable [IsPrincipalIdealRing R]

/-- Nonzero coordinate image supplies generator/lift and whole split. -/
theorem split_of_nonzero_range (π : V →ₗ[R] R) (hI : LinearMap.range π ≠ ⊥) :
    Nonempty ((R × LinearMap.ker π) ≃ₗ[R] V) := by
  let I : Ideal R := LinearMap.range π
  let g := Submodule.IsPrincipal.generator I
  have hg : g ≠ 0 := by
    intro hz
    have hh : Submodule.span R ({g} : Set R) = ⊥ := by rw [hz]; simp
    exact hI ((Submodule.IsPrincipal.span_singleton_generator I).symm.trans hh)
  have hgmem : g ∈ I := by
    rw [← Submodule.IsPrincipal.span_singleton_generator I]
    exact Submodule.subset_span (Set.mem_singleton g)
  obtain ⟨u,hu⟩ : ∃ u : V, π u = g := hgmem
  have hs : Function.Surjective (splitMap π u) := by
    intro x
    have hx : π x ∈ Submodule.span R ({g} : Set R) := by
      rw [Submodule.IsPrincipal.span_singleton_generator I]
      exact ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
    have hk : x-a • u ∈ LinearMap.ker π := by
      change π (x-a • u) = 0
      rw [map_sub,map_smul,hu]
      exact sub_eq_zero.mpr ha.symm
    refine ⟨(a,⟨x-a • u,hk⟩),?_⟩
    rw [splitMap_apply]
    change a • u + (x-a • u) = x
    exact (add_comm _ _).trans (sub_add_cancel _ _)
  exact ⟨LinearEquiv.ofBijective (splitMap π u) ⟨splitMap_injective π u g hu hg,hs⟩⟩

end LocalDensityMass.LeftPrincipalLinearSplit
