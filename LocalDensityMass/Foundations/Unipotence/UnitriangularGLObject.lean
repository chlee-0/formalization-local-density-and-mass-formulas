import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace LocalDensityMass.Unitriangular
variable (A : Type u) [CommRing A] (n : ℕ)
abbrev glObject : Over (NaiveOrthogonal.Base (A := A)) :=
  Over.mk (NaiveOrthogonal.projection (0 : Matrix (Fin n) (Fin n) A))
end LocalDensityMass.Unitriangular
