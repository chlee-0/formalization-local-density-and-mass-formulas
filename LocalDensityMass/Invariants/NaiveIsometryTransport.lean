import LocalDensityMass.Foundations.OrthogonalGroups.IntegralIsometry
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonal

/-! Change integral coordinates on both arrays of the naive group. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section07

open BasedLattice Matrix

universe u

section Matrices

variable {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] {n m : ℕ}
  {H : Matrix (Fin n) (Fin n) A} {J : Matrix (Fin m) (Fin m) A}

private def conjugatePoint
    (c : Matrix (Fin m) (Fin n) T) (d : Matrix (Fin n) (Fin m) T)
    (hcd : c * d = 1) (hdc : d * c = 1)
    (hgram : c.transpose * J.map (algebraMap A T) * c = H.map (algebraMap A T))
    (p : NaiveOrthogonal.Point H T) : NaiveOrthogonal.Point J T where
  matrix := c * p.matrix * d
  inverse := c * p.inverse * d
  mul_inverse := by
    calc
      _ = c * (p.matrix * (d * c) * p.inverse) * d := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdc, Matrix.mul_one, p.mul_inverse, Matrix.mul_one, hcd]
  inverse_mul := by
    calc
      _ = c * (p.inverse * (d * c) * p.matrix) * d := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdc, Matrix.mul_one, p.inverse_mul, Matrix.mul_one, hcd]
  gram_eq := by
    calc
      _ = d.transpose *
          (p.matrix.transpose * (c.transpose * J.map (algebraMap A T) * c) * p.matrix) * d := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = d.transpose * (c.transpose * J.map (algebraMap A T) * c) * d := by
        rw [hgram, p.gram_eq]
      _ = (c * d).transpose * J.map (algebraMap A T) * (c * d) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J.map (algebraMap A T) := by rw [hcd]; simp

end Matrices

variable {A F : Type u} [CommRing A] [IsDomain A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F] {n m : ℕ}
  {L : BasedLattice A F n} {M : BasedLattice A F m} (e : L.IntegralIsometry M)

local notation "C" => LinearMap.toMatrix' (LinearEquiv.toLinearMap
  (QuadraticMap.IsometryEquiv.toLinearEquiv e))
local notation "D" => LinearMap.toMatrix' (LinearEquiv.toLinearMap
  (LinearEquiv.symm (QuadraticMap.IsometryEquiv.toLinearEquiv e)))

private theorem coordinate_mul_inverse (f : (Fin n → A) ≃ₗ[A] (Fin m → A)) :
    f.toLinearMap.toMatrix' * f.symm.toLinearMap.toMatrix' = 1 := by
  have h : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact f.apply_symm_apply x
  rw [← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]

private theorem coordinate_gram : (C).transpose * M.gram * C = L.gram := by
  have hPair : M.h.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap = L.h := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact e.pairing x y
  have hMatrix := congrArg LinearMap.BilinForm.toMatrix' hPair
  rw [LinearMap.BilinForm.toMatrix'_comp] at hMatrix
  simpa only [BasedLattice.h, LinearMap.BilinForm.toMatrix'_toBilin'] using hMatrix

/-- The two inverse arrays transport through the integral isometry over
every receiving algebra. -/
def integralIsometry_naivePoint {T : Type u} [CommRing T] [Algebra A T]
    (p : NaiveOrthogonal.Point L.gram T) : NaiveOrthogonal.Point M.gram T :=
  conjugatePoint ((C).map (algebraMap A T)) ((D).map (algebraMap A T))
    (by
      simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
        congrArg (fun X => X.map (algebraMap A T)) (coordinate_mul_inverse e.toLinearEquiv))
    (by
      simpa only [LinearEquiv.symm_symm, Matrix.map_mul,
        Matrix.map_one _ (map_zero _) (map_one _)] using
        congrArg (fun X => X.map (algebraMap A T)) (coordinate_mul_inverse e.toLinearEquiv.symm))
    (by
      simpa only [Matrix.map_mul, Matrix.transpose_map] using
        congrArg (fun X => X.map (algebraMap A T)) (coordinate_gram e))
    p

/-- Both conjugations commute with scalar maps, also for nonflat algebras. -/
theorem integralIsometry_naivePoint_natural
    {T U : Type u} [CommRing T] [CommRing U] [Algebra A T] [Algebra A U]
    (φ : T →ₐ[A] U) (p : NaiveOrthogonal.Point L.gram T) :
    (integralIsometry_naivePoint e p).map M.gram φ =
      integralIsometry_naivePoint e (p.map L.gram φ) := by
  have h : φ ∘ algebraMap A T = algebraMap A U := funext φ.commutes
  apply NaiveOrthogonal.Point.ext <;>
    simp only [integralIsometry_naivePoint, conjugatePoint, NaiveOrthogonal.Point.map,
      Matrix.map_mul, Matrix.map_map, h]

/-- The universal whole naive point gives the coordinate-ring map. -/
def integralIsometry_naiveCoordinates : NaiveOrthogonal.Ring M.gram →ₐ[A] NaiveOrthogonal.Ring L.gram :=
  NaiveOrthogonal.lift M.gram (integralIsometry_naivePoint e
    (NaiveOrthogonal.represented L.gram (AlgHom.id A (NaiveOrthogonal.Ring L.gram))))

/-- The coordinate-ring map represents transport of the whole point. -/
theorem integralIsometry_naiveCoordinates_represented
    {T : Type u} [CommRing T] [Algebra A T] (f : NaiveOrthogonal.Ring L.gram →ₐ[A] T) :
    NaiveOrthogonal.represented M.gram (f.comp (integralIsometry_naiveCoordinates e)) =
      integralIsometry_naivePoint e (NaiveOrthogonal.represented L.gram f) := by
  rw [NaiveOrthogonal.represented_natural, integralIsometry_naiveCoordinates,
    NaiveOrthogonal.represented_lift, integralIsometry_naivePoint_natural,
    ← NaiveOrthogonal.represented_natural, AlgHom.comp_id]

end LocalDensityMass.Manuscript.Section07
