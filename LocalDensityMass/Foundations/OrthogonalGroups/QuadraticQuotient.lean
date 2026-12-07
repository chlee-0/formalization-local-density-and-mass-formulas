import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Quadratic radicals and descent, without assuming polar nondegeneracy. -/

namespace LocalDensityMass
namespace Quadratic
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
variable (Q : QuadraticMap R M N)

/-- The quadratic radical requires both zero quadratic value and zero polar
pairing. It is not the polar radical in characteristic two. -/
def radical : Submodule R M where
  carrier := {z | Q z = 0 ∧ ∀ x, QuadraticMap.polar Q z x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x z hx hz
    constructor
    · rw [QuadraticMap.map_add Q, hx.1, hz.1, hx.2 z]
      simp
    · intro y
      rw [Q.polar_add_left, hx.2 y, hz.2 y, add_zero]
  smul_mem' := by
    intro a x hx
    constructor
    · rw [Q.map_smul, hx.1, smul_zero]
    · intro y
      rw [Q.polar_smul_left, hx.2 y, smul_zero]

@[simp] theorem mem_radical (z : M) :
    z ∈ radical Q ↔ Q z = 0 ∧ ∀ x, QuadraticMap.polar Q z x = 0 := Iff.rfl

variable (S : Submodule R M) (hS : S ≤ radical Q)

def quotientValue : M ⧸ S → N :=
  Quotient.lift Q (by
    intro x y hxy
    have hz := hS ((S.quotientRel_def).mp hxy)
    have h := QuadraticMap.map_add Q (x - y) y
    simpa only [sub_add_cancel, hz.1, hz.2 y, zero_add, add_zero] using h)

@[simp] theorem quotientValue_mk (x : M) :
    quotientValue Q S hS (Submodule.Quotient.mk x) = Q x := rfl

/-- Descent to a submodule of the quadratic radical. Every compatibility
condition is supplied by the visible containment hypothesis. -/
def quotient : QuadraticMap R (M ⧸ S) N :=
  QuadraticMap.ofPolar (quotientValue Q S hS)
    (by
      intro a x
      refine Submodule.Quotient.induction_on S x ?_
      intro x
      change Q (a • x) = (a * a) • Q x
      exact Q.map_smul a x)
    (by
      intro x z y
      refine Submodule.Quotient.induction_on S x ?_
      intro x
      refine Submodule.Quotient.induction_on S z ?_
      intro z
      refine Submodule.Quotient.induction_on S y ?_
      intro y
      change QuadraticMap.polar Q (x + z) y =
        QuadraticMap.polar Q x y + QuadraticMap.polar Q z y
      exact Q.polar_add_left x z y)
    (by
      intro a x y
      refine Submodule.Quotient.induction_on S x ?_
      intro x
      refine Submodule.Quotient.induction_on S y ?_
      intro y
      change QuadraticMap.polar Q (a • x) y = a • QuadraticMap.polar Q x y
      exact Q.polar_smul_left a x y)

@[simp] theorem quotient_mk (x : M) :
    quotient Q S hS (Submodule.Quotient.mk x) = Q x := rfl

@[simp] theorem quotient_polar_mk (x y : M) :
    QuadraticMap.polar (quotient Q S hS) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) = QuadraticMap.polar Q x y := rfl

/-- The radical of the descended form pulls back to the quadratic
radical. In the lattice application this identifies `Z_i/πB_i`. -/
theorem radical_quotient_comap :
    (radical (quotient Q S hS)).comap S.mkQ = radical Q := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y
    exact hx.2 (Submodule.Quotient.mk y)
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro z
    refine Submodule.Quotient.induction_on S z ?_
    intro y
    exact hx.2 y

/-- The canonical quotient has zero quadratic radical. This does not assert
that its polar form is nondegenerate. -/
theorem radical_quotient_eq_bot :
    radical (quotient Q (radical Q) le_rfl) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radical Q) z
  apply (Submodule.Quotient.mk_eq_zero (radical Q)).mpr
  constructor
  · exact hz.1
  · intro y
    exact hz.2 (Submodule.Quotient.mk y)

end Quadratic
end LocalDensityMass
