import LocalDensityMass.Foundations.AffineGeometry.Coordinates.UniversalPointCoordinates
import LocalDensityMass.Geometry.Smoothening.GenericCotangentRank

/-! Entire evaluation and counit of the same universal point.
These maps do not assert preservation of a canonical sublattice or define phi. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The entire universal matrix point recovers the coordinate map. -/
theorem universalPoint_coordinateMap (m : ℕ) :
    NaiveOrthogonal.lift L.gram (L.universalPoint D m) =
      L.geometricDilatationSourceCoordinateMap D m :=
  (NaiveOrthogonal.represented L.gram).symm_apply_apply _

/-- Both arrays are the images of the forward/inverse generators. -/
theorem universalPoint_coordinates (m : ℕ) (j k : Fin n) :
    (L.universalPoint D m).matrix j k =
      L.geometricDilatationSourceCoordinateMap D m
        (Ideal.Quotient.mk _ (MvPolynomial.X (false, j, k))) ∧
    (L.universalPoint D m).inverse j k =
      L.geometricDilatationSourceCoordinateMap D m
        (Ideal.Quotient.mk _ (MvPolynomial.X (true, j, k))) := ⟨rfl, rfl⟩

/-- Every algebra evaluation retains the entire represented point. -/
theorem universalPoint_map (m : ℕ)
    {T : Type u} [CommRing T] [Algebra A T]
    (f : (L.geometricDilatationStage D m).carrier →ₐ[A] T) :
    NaiveOrthogonal.Point.mapHom L.gram f (L.universalPoint D m) =
      NaiveOrthogonal.represented L.gram
        (f.comp (L.geometricDilatationSourceCoordinateMap D m)) :=
  (NaiveOrthogonal.represented_natural L.gram f _).symm

/-- The source counit evaluates both universal arrays to the full identity. -/
theorem universalPoint_counit (m : ℕ) :
    NaiveOrthogonal.Point.mapHom L.gram
      (AffineEtaleReduction.counit (A := A) (L.geometricDilatationStage D m).carrier)
      (L.universalPoint D m) = 1 := by
  rw [universalPoint_map, geometricDilatationSourceCoordinateMap_counit]
  exact NaiveOrthogonal.represented_lift L.gram 1

end LocalDensityMass.BasedLattice
