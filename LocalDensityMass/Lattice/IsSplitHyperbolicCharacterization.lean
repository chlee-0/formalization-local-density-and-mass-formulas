import LocalDensityMass.Lattice.IsSplitHyperbolicIsometry

/-! The IsSplit predicate is equivalent to the hyperbolic normal
form. The converse uses the first-coordinate singular subspace and the
quadratic isometry, not a polar-form or dimension surrogate. -/
noncomputable section
namespace LocalDensityMass
open Module
universe u

/-- Characterize the half-dimensional Q-zero predicate by a hyperbolic isometry, including r=0. -/
theorem isSplit_iff_hyperbolicIsometry {k V : Type u} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (r : ℕ) (hB : Q.polarBilin.Nondegenerate)
    (hdim : Module.finrank k V = 2 * r) :
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q ↔
      Nonempty ((QuadraticMap.pi (fun _ : Fin r =>
        QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k))).IsometryEquiv Q) := by
  classical
  constructor
  · exact isSplit_hyperbolicIsometry Q r hB hdim
  · rintro ⟨L⟩
    let j : (Fin r → k) →ₗ[k] (Fin r → k × k) :=
      LinearMap.pi (fun i => (LinearMap.inl k k k).comp (LinearMap.proj i))
    have hj : Function.Injective j := by
      intro x y hxy
      funext i
      exact congrArg (fun z : Fin r → k × k => (z i).1) hxy
    let f : (Fin r → k) →ₗ[k] V := L.toLinearEquiv.toLinearMap.comp j
    have hf : Function.Injective f := L.toLinearEquiv.injective.comp hj
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hf]
      simp [Module.finrank_pi, hdim, Nat.mul_comm]
    · intro w
      obtain ⟨x, hx⟩ := w.property
      change Q (w : V) = 0
      rw [← hx]
      change Q (L (j x)) = 0
      rw [L.map_app]
      simp [j, QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply]

end LocalDensityMass
