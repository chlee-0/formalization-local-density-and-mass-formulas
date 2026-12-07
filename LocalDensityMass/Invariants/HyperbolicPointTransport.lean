import LocalDensityMass.Invariants.HyperbolicExtension
import LocalDensityMass.Lattice.HyperbolicModelExtension

/-! The two point extensions commute with the ordered last-plane isometry. -/

noncomputable section

open Matrix

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
  (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin (k + 1) → ℕ)

local notation "E" =>
  LinearMap.toMatrix' (LinearEquiv.toLinearMap
    (QuadraticMap.IsometryEquiv.toLinearEquiv (hyperbolicLastPlaneIsometry D L t)))

/-- In coordinates, extending an integral matrix across the full family
commutes with extending it first across the prefix and then across the last plane. -/
theorem hyperbolicLastPlane_matrixExtension (P : Matrix (Fin n) (Fin n) A) :
    E * hyperbolicMatrixExtension (k := k + 1) P =
      hyperbolicMatrixExtension (k := 1)
        (hyperbolicMatrixExtension (k := k) P) * E := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ :=
    (twistCoordinates (A := A) (n := n) (k := k + 1)).surjective z
  change (E * hyperbolicMatrixExtension (k := k + 1) P).mulVec
      (twistCoordinates (x, y)) =
    (hyperbolicMatrixExtension (k := 1) (hyperbolicMatrixExtension (k := k) P) *
      E).mulVec (twistCoordinates (x, y))
  simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
    hyperbolicMatrixExtension_coordinates, hyperbolicLastPlaneIsometry_coordinates]

/-- The naive point keeps both the forward and inverse matrices
under the same last-plane coordinate change. -/
theorem hyperbolicLastPlane_pointExtension (g : NaiveOrthogonal.Point L.gram A) :
    let prefixSum := multiHyperbolicSum D L (Fin.init t)
    let flatPoint := L.hyperbolicNaivePoint D t g
    let nestedPoint := prefixSum.hyperbolicNaivePoint D (fun _ : Fin 1 => t (Fin.last k))
      (L.hyperbolicNaivePoint D (Fin.init t) g)
    E * flatPoint.matrix = nestedPoint.matrix * E ∧
      E * flatPoint.inverse = nestedPoint.inverse * E := by
  dsimp only
  simp only [hyperbolicNaivePoint_matrix, hyperbolicNaivePoint_inverse]
  exact ⟨hyperbolicLastPlane_matrixExtension D L t g.matrix,
    hyperbolicLastPlane_matrixExtension D L t g.inverse⟩

end LocalDensityMass.Manuscript.Section07
