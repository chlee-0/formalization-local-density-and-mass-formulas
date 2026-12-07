import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Complete inverse-matrix point to integral isometry formulation. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix Module
universe u
variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n) (π : A) (i : ℕ) (hπ : π ≠ 0)

/-- An inverse-matrix point supplies the integral isometry. -/
def originalPointIsometry (g : NaiveOrthogonal.Point L.gram A) : L.IntegralIsometry L where
  toLinearEquiv := NaiveOrthogonal.linearEquiv L.gram (Pi.basisFun A (Fin n)) g
  map_app' x := NaiveOrthogonal.linearEquiv_preserves L.gram (Pi.basisFun A (Fin n)) L.h
    (by simp [h, LinearMap.BilinForm.toMatrix_basisFun]) g x x

omit [CharZero A] in
/-- All vectors retain their matrix values. -/
theorem originalPointIsometry_apply (g : NaiveOrthogonal.Point L.gram A) (x : Fin n → A) :
    L.originalPointIsometry g x = g.matrix *ᵥ x := by
  change Matrix.toLin (Pi.basisFun A (Fin n)) (Pi.basisFun A (Fin n)) g.matrix x = _
  rw [Matrix.toLin_eq_toLin']
  rfl

end LocalDensityMass.BasedLattice
