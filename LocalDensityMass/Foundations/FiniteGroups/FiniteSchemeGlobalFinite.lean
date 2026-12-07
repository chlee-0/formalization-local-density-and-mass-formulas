import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (E : Over (Spec (CommRingCat.of k)))

/-- The finite structure map derives affineness of the entire target. -/
theorem finiteScheme_isAffine [IsFinite E.hom] : IsAffine E.left :=
  @isAffine_of_isAffineHom E.left (Spec (.of k)) E.hom inferInstance inferInstance

/-- Finite scheme structure gives finite dimension of same global ring. -/
theorem finiteScheme_globalFinite [IsFinite E.hom] :
    Module.Finite k (NaiveOrthogonal.globalRing E) := by
  have h : E.hom.appTop.hom.Finite := E.hom.finite_app ⊤
    (show IsAffineOpen (⊤ : (Spec (.of k)).Opens) from isAffineOpen_top _)
  have hi := RingHom.Finite.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective
  apply RingHom.finite_algebraMap.mp
  change (NaiveOrthogonal.globalHomEquiv E.left (.of k) E.hom).hom.Finite
  rw [NaiveOrthogonal.globalHomEquiv_eq]
  exact h.comp hi

end LocalDensityMass.ComponentAffine
