import LocalDensityMass.Geometry.Smoothening.SmootheningGroup

/-! Complete smooth-algebra point lifts and entire comparison maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Every smooth algebra isometry point gives its unique source
coordinate map. All matrix coordinates and inverse matrices are retained. -/
def isometryAlgebraMap (m : ℕ) (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.Smooth A S] (p : NaiveOrthogonal.Point L.gram S) :
    (L.geometricDilatationStage D m).carrier →ₐ[A] S :=
  (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S).symm p

/-- The entire naive algebra evaluation is exactly the isometry point. -/
theorem isometryAlgebraMap_comparison (m : ℕ) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra.Smooth A S] (p : NaiveOrthogonal.Point L.gram S) :
    (L.isometryAlgebraMap D m S p).comp (L.geometricDilatationSourceCoordinateMap D m) =
      NaiveOrthogonal.lift L.gram p := by
  apply (NaiveOrthogonal.represented L.gram).injective
  rw [NaiveOrthogonal.represented_lift]
  rw [← geometricDilatationSource_smoothAlgebraIsometryEquiv_apply]
  exact (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S).apply_symm_apply p

/-- Isometry lifts commute with all scalar maps between smooth targets, without assuming that the scalar map is smooth or flat. -/
theorem isometryAlgebraMap_natural (m : ℕ) {S T : Type u}
    [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    [CommRing T] [Algebra A T] [Algebra.Smooth A T]
    (φ : S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S) :
    φ.comp (L.isometryAlgebraMap D m S p) =
      L.isometryAlgebraMap D m T (NaiveOrthogonal.Point.mapHom L.gram φ p) := by
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m T).injective
  rw [geometricDilatationSource_smoothAlgebraIsometryEquiv_natural]
  change NaiveOrthogonal.Point.mapHom L.gram φ
    ((L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S)
      ((L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m S).symm p)) = _
  simp only [isometryAlgebraMap, Equiv.apply_symm_apply]

end LocalDensityMass.BasedLattice
