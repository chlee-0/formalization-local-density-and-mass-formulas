import LocalDensityMass.Lattice.IsSplitHyperbolicIsometry
import LocalDensityMass.Foundations.FiniteGroups.FiniteTracePlanes
import Mathlib.Logic.Equiv.Prod

/-! Forward split trace sums on the quadratic space.
The explicit split premise supplies a quadratic isometry internally. -/
noncomputable section
open scoped BigOperators

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every nonzero scalar trace sum of a split full-polar quadratic form is q^r.
The empty quadratic space is included. No basis or count is supplied by callers. -/
theorem sum_quadratic_of_isSplit (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r)
    (hsplit : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) (t : k) (ht : t ≠ 0) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    (∑ v : V, character k (t * Q v)) = (Nat.card k : ℂ) ^ r := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  letI : DecidableEq (Fin r) := Classical.decEq (Fin r)
  obtain ⟨e⟩ := isSplit_hyperbolicIsometry Q r hB hdim hsplit
  let E : ((Fin r → k) × (Fin r → k)) ≃ V :=
    (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => k) (fun _ => k)).symm.trans
      e.toLinearEquiv.toEquiv
  have hQ (x y : Fin r → k) : Q (E (x, y)) = ∑ i, x i * y i := by
    change Q (e (fun i => (x i, y i))) = _
    rw [e.map_app]
    simp only [QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
  calc
    (∑ v : V, character k (t * Q v)) =
        ∑ z : (Fin r → k) × (Fin r → k), character k (t * Q (E z)) :=
      (E.sum_comp (fun v : V => character k (t * Q v))).symm
    _ = ∑ x : Fin r → k, ∑ y : Fin r → k,
        character k (t * ∑ i, x i * y i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [hQ]
    _ = (Nat.card k : ℂ) ^ r := by
      simpa only [zero_mul, zero_add, add_zero, Finset.sum_const_zero,
        AddChar.map_zero_eq_one, mul_one, Fintype.card_fin] using
        sum_planes_of_ne_zero k (fun _ : Fin r => 0) (fun _ : Fin r => 0) t ht

end LocalDensityMass.FiniteTrace
