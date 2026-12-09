import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace LocalDensityMass.AffineGeometricFinite
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A genuinely surjective finite-type affine scheme map lifts every closed-field
point with all coordinates. This is restricted to algebraically closed fields. -/
theorem closed_field_points_surjective
    {G H : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom]
    (f : G ⟶ H) [Surjective f.left] :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) k ⟶ G => p ≫ f) := by
  let R := NaiveOrthogonal.globalRing H
  let S := NaiveOrthogonal.globalRing G
  letI := ComponentAffine.globalFiniteType G
  let φ := NaiveOrthogonal.globalPullback f
  letI : Surjective (AffineEtaleReduction.affineMap φ).left := AffineFieldFlat.coordinate_surjective f
  intro p
  let ε := AffineEtaleReduction.coordinates R (p ≫ (ComponentAffine.globalIso H).hom)
  obtain ⟨ψ,hψ⟩ := (GeometricImagePoint.image_iff_lift φ ε).mp
    (Set.range_eq_univ.mpr (AffineEtaleReduction.affineMap φ).left.surjective ▸ Set.mem_univ _)
  refine ⟨AffineEtaleReduction.affineMap ψ ≫ (ComponentAffine.globalIso G).inv,?_⟩
  apply (cancel_mono (ComponentAffine.globalIso H).hom).mp
  rw [Category.assoc,Category.assoc]
  have he : (ComponentAffine.globalIso G).inv ≫ f ≫ (ComponentAffine.globalIso H).hom =
      AffineEtaleReduction.affineMap φ := (AffineFieldFlat.coordinate_expression f).symm
  rw [he,← AffineEtaleReduction.affineMap_comp,hψ]
  exact AffineEtaleReduction.affineMap_coordinates R _

end LocalDensityMass.AffineGeometricFinite

namespace LocalDensityMass.AffineGeometricFinite
variable {k : Type u} [Field k]
/-- Own affine and finite-type geometry is preserved by the scheme pullback. -/
theorem field_geometry (G : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine G.left] [LocallyOfFiniteType G.hom]
    {S : Scheme.{u}} [IsAffine S] (b : S ⟶ NaiveOrthogonal.Base (A := k)) :
    IsAffine ((Over.pullback b).obj G).left ∧
      LocallyOfFiniteType ((Over.pullback b).obj G).hom := by
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  change IsAffine (pullback G.hom b) ∧ LocallyOfFiniteType (pullback.snd G.hom b)
  exact ⟨inferInstance, inferInstance⟩
end LocalDensityMass.AffineGeometricFinite
