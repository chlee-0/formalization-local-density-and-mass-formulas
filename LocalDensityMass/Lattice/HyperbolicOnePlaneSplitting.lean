import LocalDensityMass.Geometry.Components.OddComponents.AuxiliaryPlaneTwist
import LocalDensityMass.Lattice.ScaledHyperbolicSplitting

/-! The odd residual indices in `lem:beta-hyperbolic-extension`, on the same
one-plane sum used by the model extension. -/

noncomputable section

namespace LocalDensityMass.BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}

private def onePlaneFamilyCoordinates :
    ((Fin n → A) × (Fin 2 → A)) ≃ₗ[A] ((Fin n → A) × (Fin 1 → Fin 2 → A)) where
  toFun x := (x.1, fun _ => x.2)
  invFun x := (x.1, x.2 0)
  left_inv _ := rfl
  right_inv x := by
    refine Prod.ext rfl ?_
    funext j
    exact congrArg x.2 (Subsingleton.elim (0 : Fin 1) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The scaled splitting on the very lattice used by the one-plane model extension. -/
def hyperbolicOnePlaneSplitting (D : DyadicBase A κ) (L : BasedLattice A F n)
    (s : ℕ) : ScaledHyperbolicSplitting D s L (multiHyperbolicSum D L (fun _ : Fin 1 => s)) where
  coordinates := onePlaneFamilyCoordinates.trans twistCoordinates
  pairing x y := by
    change (multiHyperbolicSum D L (fun _ : Fin 1 => s)).h
        (twistCoordinates (x.1, fun _ : Fin 1 => x.2))
        (twistCoordinates (y.1, fun _ : Fin 1 => y.2)) = _
    rw [multiHyperbolicSum_pairing, Fin.sum_univ_one]

/-- Adding a single scaled hyperbolic plane preserves the odd residual indices. -/
theorem hyperbolicOnePlane_oddResidualIndices (D : DyadicBase A κ)
    (L : BasedLattice A F n) (s : ℕ) :
    (multiHyperbolicSum D L (fun _ : Fin 1 => s)).oddResidualIndices D = L.oddResidualIndices D :=
  (hyperbolicOnePlaneSplitting D L s).oddResidualIndices_eq

end LocalDensityMass.BasedLattice
