import LocalDensityMass.Foundations.OrthogonalGroups.FullPolarCoordinates
import LocalDensityMass.Foundations.FiniteGroups.FiniteTracePlanes

/-!
The trace-character sum on the quadratic space, in full-polar coordinates. This is the vector-sum step of the trace-Arf argument;
both quadratic diagonals remain, and no splitness criterion is asserted here.
-/
noncomputable section
open scoped BigOperators
open Module

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

local instance {I : Type*} : DecidableEq I := Classical.decEq I

/-- Vector Gauss sums for every scalar, with an internal finite carrier
and paired basis. The zero space and zero scalar are included. -/
theorem sum_quadratic (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    ∃ (b : Basis (Fin r ⊕ Fin r) k V)
      (C : ((Fin r → k) × (Fin r → k)) ≃ₗ[k] V),
      (∀ x y, C (x, y) = (∑ i, x i • b (Sum.inr i)) + ∑ i, y i • b (Sum.inl i)) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0) ∧
      (∀ x y, Q (C (x, y)) = ∑ i,
        (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2)) ∧
      (∀ t : k, ∑ v : V, character k (t * Q v) =
        if t = 0 then (Nat.card k : ℂ) ^ (2 * r) else
          (Nat.card k : ℂ) ^ r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i)))) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  obtain ⟨b, C, hC, hee, hff, hef, hQ⟩ := fullPolar_coordinates Q hB r hdim
  refine ⟨b, C, hC, hee, hff, hef, hQ, ?_⟩
  intro t
  letI : DecidableEq (Fin r) := Classical.decEq (Fin r)
  calc
    (∑ v : V, character k (t * Q v)) =
        ∑ z : (Fin r → k) × (Fin r → k), character k (t * Q (C z)) :=
      (C.toEquiv.sum_comp (fun v : V => character k (t * Q v))).symm
    _ = ∑ x : Fin r → k, ∑ y : Fin r → k, character k (t * Q (C (x, y))) :=
      Fintype.sum_prod_type _
    _ = ∑ x : Fin r → k, ∑ y : Fin r → k,
        character k (t * ∑ i,
          (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [hQ]
    _ = if t = 0 then (Nat.card k : ℂ) ^ (2 * r) else
        (Nat.card k : ℂ) ^ r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
      simpa only [Fintype.card_fin] using
        sum_planes k (fun i => Q (b (Sum.inr i))) (fun i => Q (b (Sum.inl i))) t

end LocalDensityMass.FiniteTrace
