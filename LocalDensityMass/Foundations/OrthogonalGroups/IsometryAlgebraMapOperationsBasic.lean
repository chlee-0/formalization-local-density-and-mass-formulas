import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroupBasic
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.UniversalPointCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineTensorBasic

/-! COMPLETE integral counit/coinverse/comultiplication coordinate laws. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- The old smooth integral identity has the entire source counit. -/
theorem isometryAlgebraMap_one (m : ℕ) :
    L.isometryAlgebraMap D m S 1 =
      (Algebra.ofId A S).comp
        (AffineEtaleReduction.counit (A := A) (L.geometricDilatationStage D m).carrier) := by
  have h := (L.smoothIsometryPointHom D S m).map_one
  rw [L.smoothIsometryPointHom_coordinates] at h
  have hc := congrArg (AffineEtaleReduction.coordinates
    (L.geometricDilatationStage D m).carrier) h
  rw [AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_one] at hc
  exact hc

/-- The old integral inverse recovers the entire extracted source coinverse. -/
theorem isometryAlgebraMap_inv (m : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    L.isometryAlgebraMap D m S p⁻¹ =
      (L.isometryAlgebraMap D m S p).comp
        (AffineEtaleReduction.coinverse (A := A) (L.geometricDilatationStage D m).carrier) := by
  have h := (L.smoothIsometryPointHom D S m).map_inv p
  rw [L.smoothIsometryPointHom_coordinates, L.smoothIsometryPointHom_coordinates] at h
  have hc := congrArg (AffineEtaleReduction.coordinates
    (L.geometricDilatationStage D m).carrier) h
  rw [AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_inv,
    AffineEtaleReduction.coordinates_affineMap] at hc
  exact hc

/-- The integral source multiplication, on every smooth algebra test. -/
theorem isometryAlgebraMap_mul (m : ℕ) (p q : NaiveOrthogonal.Point L.gram S) :
    L.isometryAlgebraMap D m S (p * q) =
      (Algebra.TensorProduct.productMap (L.isometryAlgebraMap D m S p)
        (L.isometryAlgebraMap D m S q)).comp
          (AffineEtaleReduction.comultiplication (A := A) (L.geometricDilatationStage D m).carrier) := by
  have h := (L.smoothIsometryPointHom D S m).map_mul p q
  rw [L.smoothIsometryPointHom_coordinates, L.smoothIsometryPointHom_coordinates,
    L.smoothIsometryPointHom_coordinates] at h
  have hc := congrArg (AffineEtaleReduction.coordinates
    (L.geometricDilatationStage D m).carrier) h
  rw [AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_mul,
    AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_affineMap] at hc
  exact hc

/-- The universal old product over the smooth tensor square has exactly
the same entire source comultiplication. -/
theorem isometryAlgebraMap_universal_product (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
    let R := (L.geometricDilatationStage D m).carrier
    letI : Algebra.Smooth A (R ⊗[A] R) := Algebra.Smooth.comp A R _
    L.isometryAlgebraMap D m (R ⊗[A] R)
      (NaiveOrthogonal.Point.mapHom L.gram Algebra.TensorProduct.includeLeft
        (L.universalPoint D m) *
       NaiveOrthogonal.Point.mapHom L.gram Algebra.TensorProduct.includeRight
        (L.universalPoint D m)) =
      AffineEtaleReduction.comultiplication (A := A) R := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  letI : Algebra.Smooth A ((L.geometricDilatationStage D m).carrier ⊗[A]
      (L.geometricDilatationStage D m).carrier) :=
    Algebra.Smooth.comp A (L.geometricDilatationStage D m).carrier _
  dsimp only
  rw [L.isometryAlgebraMap_mul D m,
    L.isometryAlgebraMap_universal_map D m hm,
    L.isometryAlgebraMap_universal_map D m hm,
    ComponentAffine.productMap_inclusions, AlgHom.id_comp]

end LocalDensityMass.BasedLattice
