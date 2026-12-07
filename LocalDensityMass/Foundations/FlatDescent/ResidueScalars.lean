import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticQuotient
import Mathlib.Algebra.Module.RingHom
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Finiteness.Basic

/-! Scalar descent along a surjective residue homomorphism, using Mathlib's
`Function.Surjective.moduleLeft`, with its annihilation condition proved. -/

noncomputable section
namespace LocalDensityMass.ResidueScalars
variable {A κ M : Type*} [CommRing A] [CommRing κ] [AddCommGroup M] [Module A M]
variable (ρ : A →+* κ) (hρ : Function.Surjective ρ)
variable (hk : ∀ a : A, ρ a = 0 → ∀ x : M, a • x = 0)

def scalarAction : SMul κ M := ⟨fun a x => (hρ a).choose • x⟩

include hk in
theorem scalarAction_map (a : A) (x : M) :
    @SMul.smul κ M (scalarAction ρ hρ) (ρ a) x = a • x := by
  change (hρ (ρ a)).choose • x = a • x
  have hd : ρ ((hρ (ρ a)).choose - a) = 0 := by
    rw [map_sub, (hρ (ρ a)).choose_spec, sub_self]
  have hz := hk _ hd x
  rw [sub_smul] at hz
  exact sub_eq_zero.mp hz

def module : Module κ M := by
  letI : SMul κ M := scalarAction ρ hρ
  exact hρ.moduleLeft ρ (scalarAction_map ρ hρ hk)

theorem module_map_smul (a : A) (x : M) :
    @SMul.smul κ M (module ρ hρ hk).toSMul (ρ a) x = a • x :=
  scalarAction_map ρ hρ hk a x

theorem module_isScalarTower :
    letI := Module.compHom κ ρ
    letI := module ρ hρ hk
    IsScalarTower A κ M := by
  letI := Module.compHom κ ρ
  letI := module ρ hρ hk
  constructor
  intro a b x
  change (ρ a * b) • x = a • (b • x)
  calc
    (ρ a * b) • x = ρ a • (b • x) := mul_smul _ _ _
    _ = a • (b • x) := module_map_smul ρ hρ hk a (b • x)

theorem finiteModule [Module.Finite A M] :
    letI := module ρ hρ hk
    Module.Finite κ M := by
  letI := Module.compHom κ ρ
  letI := module ρ hρ hk
  letI := module_isScalarTower ρ hρ hk
  exact Module.Finite.of_restrictScalars_finite A κ M

/-- A quadratic map with residue-valued scalars becomes a quadratic form over
the residue ring. No lift or compatibility hypothesis is omitted. -/
def quadratic (Q : letI := Module.compHom κ ρ; QuadraticMap A M κ) :
    letI := module ρ hρ hk; QuadraticForm κ M := by
  letI := Module.compHom κ ρ
  letI := module ρ hρ hk
  refine QuadraticMap.ofPolar Q ?_ ?_ ?_
  · intro a x
    obtain ⟨b, rfl⟩ := hρ a
    change Q ((hρ (ρ b)).choose • x) = (ρ b * ρ b) * Q x
    rw [show (hρ (ρ b)).choose • x = b • x from scalarAction_map ρ hρ hk b x]
    have h := Q.map_smul b x
    change Q (b • x) = ρ (b * b) * Q x at h
    rw [map_mul] at h
    exact h
  · intro x z y
    exact Q.polar_add_left x z y
  · intro a x y
    obtain ⟨b, rfl⟩ := hρ a
    change QuadraticMap.polar Q ((hρ (ρ b)).choose • x) y =
      ρ b * QuadraticMap.polar Q x y
    rw [show (hρ (ρ b)).choose • x = b • x from scalarAction_map ρ hρ hk b x]
    exact Q.polar_smul_left b x y

@[simp] theorem quadratic_apply
    (Q : letI := Module.compHom κ ρ; QuadraticMap A M κ) (x : M) :
    quadratic ρ hρ hk Q x = Q x := rfl

/-- If πM lies in S and ker ρ=(π), the quotient is annihilated by ker ρ.
This supplies, rather than assumes, the input to scalar descent. -/
theorem quotient_kernel_annihilates (π : A) (hker : RingHom.ker ρ = Ideal.span {π})
    (S : Submodule A M) (hS : ∀ x : M, π • x ∈ S) :
    ∀ a : A, ρ a = 0 → ∀ z : M ⧸ S, a • z = 0 := by
  intro a ha z
  have ham : a ∈ Ideal.span {π} := by rw [← hker]; exact ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ham
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S z
  rw [← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.mk_eq_zero S).mpr
  rw [mul_comm b π, mul_smul]
  exact hS (b • x)

end LocalDensityMass.ResidueScalars
