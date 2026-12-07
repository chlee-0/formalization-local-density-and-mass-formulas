import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType

/-! Whole Gamma-Spec isomorphism over its base. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (E : Over (Spec (CommRingCat.of k)))

/-- The canonical global coordinate map preserves the entire base-map. -/
theorem globalIso_structure [IsAffine E.left] :
    E.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (NaiveOrthogonal.globalRing E))) = E.hom := by
  change E.left.isoSpec.hom ≫ Spec.map
    (NaiveOrthogonal.globalHomEquiv E.left (.of k) E.hom) = E.hom
  rw [NaiveOrthogonal.globalHomEquiv_eq, Spec.map_comp, ← Category.assoc]
  rw [Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom, Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- Γ–Spec is an iso OVER the base, with its inverse. -/
def globalIso [IsAffine E.left] :
    E ≅ AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E) :=
  Over.isoMk E.left.isoSpec (globalIso_structure E)

end LocalDensityMass.ComponentAffine
