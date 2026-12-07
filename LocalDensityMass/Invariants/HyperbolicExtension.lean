import LocalDensityMass.Lattice.HyperbolicOnePlaneSplitting
import LocalDensityMass.Geometry.Residual.ResidualParityIndicesIsometry

/-! Ordered one-plane extensions on the `multiHyperbolicSum`.
The empty family and the last-plane step retain the lattice coordinates. -/

noncomputable section

open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

private def splitLastPlane {A : Type u} [CommRing A] (n k : ℕ) :
    ((Fin n → A) × (Fin (k + 1) → Fin 2 → A)) ≃ₗ[A]
      (((Fin n → A) × (Fin k → Fin 2 → A)) × (Fin 1 → Fin 2 → A)) where
  toFun x := ((x.1, Fin.init x.2), fun _ => x.2 (Fin.last k))
  invFun x := (x.1.1, Fin.snoc x.1.2 (x.2 0))
  left_inv x := Prod.ext rfl (Fin.snoc_init_self x.2)
  right_inv x := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change Fin.init (Fin.snoc (α := fun _ : Fin (k + 1) => Fin 2 → A) x.1.2 (x.2 0)) = x.1.2
      simp
    · funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change Fin.snoc (α := fun _ : Fin (k + 1) => Fin 2 → A) x.1.2 (x.2 0) (Fin.last k) = x.2 0
      simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def hyperbolicLastPlaneCoordinates {A : Type u} [CommRing A] (n k : ℕ) :
    (Fin (n + 2 * (k + 1)) → A) ≃ₗ[A] (Fin ((n + 2 * k) + 2 * 1) → A) :=
  twistCoordinates.symm.trans ((splitLastPlane n k).trans
    ((twistCoordinates.prodCongr (LinearEquiv.refl A (Fin 1 → Fin 2 → A))).trans
      twistCoordinates))

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n)

/-- The sum over an empty family has exactly the form. -/
def hyperbolicEmptyIsometry (t : Fin 0 → ℕ) :
    (multiHyperbolicSum D L t).IntegralIsometry L where
  toLinearEquiv := twistCoordinates.symm.trans LinearEquiv.prodUnique
  map_app' x := by
    obtain ⟨x, rfl⟩ := twistCoordinates.surjective x
    change L.h (twistCoordinates.symm (twistCoordinates x)).1
      (twistCoordinates.symm (twistCoordinates x)).1 =
        (multiHyperbolicSum D L t).h (twistCoordinates x) (twistCoordinates x)
    simp only [LinearEquiv.symm_apply_apply, multiHyperbolicSum_pairing,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- Ordered splitting at the last plane is an integral isometry of the
full sum with the one-plane extension of the prefix. -/
def hyperbolicLastPlaneIsometry {k : ℕ} (t : Fin (k + 1) → ℕ) :
    (multiHyperbolicSum D L t).IntegralIsometry
      (multiHyperbolicSum D (multiHyperbolicSum D L (Fin.init t))
        (fun _ : Fin 1 => t (Fin.last k))) where
  toLinearEquiv := hyperbolicLastPlaneCoordinates n k
  map_app' x := by
    obtain ⟨x, rfl⟩ := twistCoordinates.surjective x
    change (multiHyperbolicSum D (multiHyperbolicSum D L (Fin.init t))
        (fun _ : Fin 1 => t (Fin.last k))).Q
        (hyperbolicLastPlaneCoordinates n k (twistCoordinates x)) =
      (multiHyperbolicSum D L t).Q (twistCoordinates x)
    simp only [hyperbolicLastPlaneCoordinates, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    change (multiHyperbolicSum D (multiHyperbolicSum D L (Fin.init t))
        (fun _ : Fin 1 => t (Fin.last k))).h
        (twistCoordinates (twistCoordinates (x.1, Fin.init x.2), fun _ => x.2 (Fin.last k)))
        (twistCoordinates (twistCoordinates (x.1, Fin.init x.2), fun _ => x.2 (Fin.last k))) =
      (multiHyperbolicSum D L t).h (twistCoordinates x) (twistCoordinates x)
    simp only [multiHyperbolicSum_pairing]
    rw [Fin.sum_univ_one, Fin.sum_univ_castSucc, add_assoc]
    rfl

/-- The isometry uses the order, with the last plane separate and
each earlier plane at its prefix index. -/
theorem hyperbolicLastPlaneIsometry_coordinates {k : ℕ} (t : Fin (k + 1) → ℕ)
    (x : (Fin n → A) × (Fin (k + 1) → Fin 2 → A)) :
    (hyperbolicLastPlaneIsometry D L t).toLinearEquiv (twistCoordinates x) =
      twistCoordinates (twistCoordinates (x.1, Fin.init x.2), fun _ => x.2 (Fin.last k)) := by
  change hyperbolicLastPlaneCoordinates n k (twistCoordinates x) = _
  simp only [hyperbolicLastPlaneCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Iterating the one-plane theorem preserves the odd indices on
the full sum, including the empty family. -/
theorem multiHyperbolicSum_oddResidualIndices {k : ℕ} (t : Fin k → ℕ) :
    (multiHyperbolicSum D L t).oddResidualIndices D = L.oddResidualIndices D := by
  induction k with
  | zero =>
      exact oddResidualIndices_of_integralIsometry D (hyperbolicEmptyIsometry D L t)
  | succ k ih =>
      exact (oddResidualIndices_of_integralIsometry D (hyperbolicLastPlaneIsometry D L t)).trans
        ((hyperbolicOnePlane_oddResidualIndices D (multiHyperbolicSum D L (Fin.init t))
          (t (Fin.last k))).trans (ih (Fin.init t)))

end LocalDensityMass.Manuscript.Section07
