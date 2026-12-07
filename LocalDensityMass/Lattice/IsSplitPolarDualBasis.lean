import LocalDensityMass.Foundations.OrthogonalGroups.FiniteQuadraticOrders
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Internal polar-dual partners for the singular halfspace in the literal IsSplit
contract. This is the first step of the reviewed hyperbolic-basis construction;
it does not assert that the partner vectors have quadratic value zero. -/
noncomputable section
namespace LocalDensityMass
open Module
universe u

/-- Choose a singular halfspace basis and full-polar dual partners internally.
The IsSplit premise is retained, including the zero-dimensional case. -/
theorem isSplit_polarDualBasis {k V : Type u} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (r : ℕ) (hB : Q.polarBilin.Nondegenerate)
    (hdim : Module.finrank k V = 2 * r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    ∃ (W : Submodule k V) (e : Basis (Fin r) k W) (f : Fin r → V),
      (∀ w : W, Q (w : V) = 0) ∧
      (∀ i j, Q.polarBilin (e i : V) (e j : V) = 0) ∧
      (∀ i j, Q.polarBilin (e i : V) (f j) = if i = j then 1 else 0) := by
  classical
  obtain ⟨W, hWdim, hW⟩ := hsplit
  have hWr : Module.finrank k W = r := by
    simpa [hdim] using hWdim
  let e : Basis (Fin r) k W := Module.finBasisOfFinrankEq k W hWr
  let p : V →ₗ[k] W := W.subtype.leftInverse
  have hp (w : W) : p (w : V) = w :=
    LinearMap.leftInverse_apply_of_inj W.ker_subtype w
  let f : Fin r → V := fun j =>
    (LinearMap.BilinForm.toDual Q.polarBilin hB).symm ((e.coord j).comp p)
  refine ⟨W, e, f, hW, ?_, ?_⟩
  · intro i j
    change Q ((e i : V) + (e j : V)) - Q (e i : V) - Q (e j : V) = 0
    have hij : Q ((e i : V) + (e j : V)) = 0 := hW (e i + e j)
    rw [hij, hW (e i), hW (e j), sub_zero, sub_zero]
  · intro i j
    calc
      Q.polarBilin (e i : V) (f j) = Q.polarBilin (f j) (e i : V) :=
        QuadraticMap.polar_comm Q _ _
      _ = ((e.coord j).comp p) (e i : V) :=
        LinearMap.BilinForm.apply_toDual_symm_apply (B := Q.polarBilin) (hB := hB) _ _
      _ = e.coord j (e i) := by change e.coord j (p (e i : V)) = _; rw [hp]
      _ = if i = j then 1 else 0 := by
        change e.repr (e i) j = _
        exact e.repr_self_apply i j

end LocalDensityMass
